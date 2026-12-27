//! Ephemeral zero-idle WebView2 quota adapter for Google Gemini Web / App (`gemini.google.com/usage`).
//!
//! Security & resource design:
//! - Users sign in once via VibeBar's own isolated WebView2 window (`open_login_window`).
//!   Session cookies remain encrypted inside the OS WebView2 profile — VibeBar never reads,
//!   decrypts, or exports cookies from Chrome/Edge or from WebView2.
//! - Each background refresh spawns an invisible WebView2 navigated to the tiny plain-text
//!   `https://gemini.google.com/robots.txt` (~180 bytes, zero SPA framework load), executes one
//!   same-origin `fetch` to `UsagePageQuery`, intercepts the compact numeric result via
//!   `on_navigation`, and **immediately calls `destroy()`** so idle memory/CPU overhead is 0.
use crate::pty_quota::{QuotaGroup, QuotaSnapshot, QuotaWindow};
use crate::storage;
use chrono::{DateTime, Utc};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{mpsc, Arc, LazyLock, Mutex};
use std::time::Duration;
use tauri::webview::PageLoadEvent;
use tauri::{AppHandle, Manager, WebviewUrl, WebviewWindowBuilder};

pub const SOURCE_ID: &str = "gemini_web_graphql";
pub const LOGIN_WINDOW_LABEL: &str = "gemini-web-login";
const CALLBACK_HOST: &str = "vibebar-gemini-cb.invalid";
const ROBOTS_URL: &str = "https://gemini.google.com/robots.txt";
const USAGE_LOGIN_URL: &str = "https://gemini.google.com/usage";
const APP_HTML_URL: &str = "https://gemini.google.com/app";
const ASSET_BASE: &str = "https://www.gstatic.com/bg3/boq-bard-web/islands/assets/";
const DEFAULT_QUERY_ID: &str = "2/5lDNmBrHIZkSoin7wYb4bP/STTnKMgWgTsrorauoKeg=";

static FETCH_LOCK: LazyLock<Mutex<()>> = LazyLock::new(|| Mutex::new(()));
static EPHEMERAL_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, Serialize, Deserialize)]
struct MarkerFile {
    pub enabled: bool,
    pub updated_at: String,
}

#[derive(Debug, Clone, Deserialize)]
struct JsPool {
    #[serde(rename = "poolType", default)]
    pool_type: String,
    #[serde(rename = "percentageUsed")]
    percentage_used: Option<f64>,
    #[serde(rename = "windowRefreshesAt")]
    window_refreshes_at: Option<String>,
}

#[derive(Debug, Clone, Deserialize)]
struct JsCallbackPayload {
    kind: String,
    #[serde(default)]
    tier: String,
    #[serde(default)]
    pools: Vec<JsPool>,
    #[serde(default)]
    error: String,
}

pub fn marker_path() -> PathBuf {
    storage::app_data_dir().join("geminiweb-session.json")
}

fn query_id_cache_path() -> PathBuf {
    storage::app_data_dir().join("geminiweb-query-id.txt")
}

pub fn mark_session_configured() {
    let path = marker_path();
    let payload = MarkerFile {
        enabled: true,
        updated_at: Utc::now().to_rfc3339(),
    };
    if let Ok(json) = serde_json::to_string_pretty(&payload) {
        let _ = storage::write_atomic_bytes(&path, json.as_bytes());
    }
}

pub fn detected_marker_path() -> Option<PathBuf> {
    let p = marker_path();
    if p.is_file() {
        return Some(p);
    }
    if storage::load_cached_snapshot_for(storage::PROVIDER_GEMINIWEB).is_some() {
        return Some(p);
    }
    None
}

fn load_cached_query_id() -> String {
    if let Ok(raw) = fs::read_to_string(query_id_cache_path()) {
        let trimmed = raw.trim();
        if !trimmed.is_empty() && trimmed.len() <= 160 {
            return trimmed.to_owned();
        }
    }
    DEFAULT_QUERY_ID.to_owned()
}

fn save_cached_query_id(id: &str) {
    let trimmed = id.trim();
    if !trimmed.is_empty() {
        let _ = storage::write_atomic_bytes(&query_id_cache_path(), trimmed.as_bytes());
    }
}

/// Extract `UsagePageQuery` persisted query signature from a Gemini web JS bundle.
pub fn extract_query_id_from_bundle(js: &str) -> Option<String> {
    static RE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r#"id:["'`]([^"'`]+)["'`],metadata:\{[^}]*\},name:["'`]UsagePageQuery["'`]"#)
            .unwrap()
    });
    RE.captures(js)
        .and_then(|c| c.get(1))
        .map(|m| m.as_str().to_owned())
}

fn discover_latest_query_id_blocking() -> Option<String> {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .ok()?;
    rt.block_on(async {
        let client = reqwest::Client::builder()
            .timeout(Duration::from_secs(12))
            .user_agent("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/136.0.0.0 Safari/537.36")
            .build()
            .ok()?;
        let html = client
            .get(APP_HTML_URL)
            .send()
            .await
            .ok()?
            .text()
            .await
            .ok()?;

        let import_re =
            Regex::new(r#"@messages/assets/(UsagePage[A-Za-z0-9_]*-[\w-]+\.js)"#).ok()?;
        for cap in import_re.captures_iter(&html) {
            let name = &cap[1];
            if name.starts_with("UsagePageError-") {
                continue;
            }
            if let Ok(resp) = client.get(format!("{ASSET_BASE}{name}")).send().await {
                if let Ok(js) = resp.text().await {
                    if let Some(id) = extract_query_id_from_bundle(&js) {
                        return Some(id);
                    }
                }
            }
        }

        let entry_re = Regex::new(
            r#"src="https://www\.gstatic\.com/bg3/boq-bard-web/islands/assets/(islands-[\w-]+\.js)""#,
        )
        .ok()?;
        let chunk_re = Regex::new(r#"["'`]\./([\w-]+\.js)["'`]"#).ok()?;
        for cap in entry_re.captures_iter(&html) {
            let entry_name = &cap[1];
            let Ok(resp) = client.get(format!("{ASSET_BASE}{entry_name}")).send().await else {
                continue;
            };
            let Ok(entry_js) = resp.text().await else {
                continue;
            };
            for route_cap in chunk_re.captures_iter(&entry_js) {
                let route_name = &route_cap[1];
                if !route_name.starts_with("usage-") {
                    continue;
                }
                let Ok(r_resp) = client.get(format!("{ASSET_BASE}{route_name}")).send().await
                else {
                    continue;
                };
                let Ok(route_js) = r_resp.text().await else {
                    continue;
                };
                if let Some(id) = extract_query_id_from_bundle(&route_js) {
                    return Some(id);
                }
                let mut candidates: Vec<String> = chunk_re
                    .captures_iter(&route_js)
                    .map(|c| c[1].to_owned())
                    .filter(|n| {
                        (n.starts_with("UsagePage") && !n.starts_with("UsagePageError-"))
                            || n.starts_with("shared-")
                    })
                    .collect();
                candidates.sort_by_key(|n| if n.starts_with("UsagePage") { 0 } else { 1 });
                for sub in candidates.into_iter().take(8) {
                    if let Ok(s_resp) = client.get(format!("{ASSET_BASE}{sub}")).send().await {
                        if let Ok(sub_js) = s_resp.text().await {
                            if let Some(id) = extract_query_id_from_bundle(&sub_js) {
                                return Some(id);
                            }
                        }
                    }
                }
            }
        }
        None
    })
}

fn build_ephemeral_fetch_script(query_id: &str) -> String {
    let query_id_json = serde_json::to_string(query_id).unwrap_or_else(|_| "\"\"".to_owned());
    format!(
        r#"(() => {{
  const send = (obj) => {{
    try {{
      const enc = encodeURIComponent(JSON.stringify(obj));
      window.location.replace("https://{CALLBACK_HOST}/?p=" + enc);
    }} catch (_) {{}}
  }};
  const findInfo = (node, depth) => {{
    if (!node || typeof node !== "object" || depth > 10) return null;
    if (node.getUsageInfo && Array.isArray(node.getUsageInfo.pools)) {{
      return node.getUsageInfo;
    }}
    for (const v of Object.values(node)) {{
      const hit = findInfo(v, depth + 1);
      if (hit && hit.pools && hit.pools.length > 0) return hit;
    }}
    return null;
  }};
  (async () => {{
    try {{
      const vars = {{
        includeUsageLimits: true,
        g1Request: {{
          entrypoints: [
            "GEMINI_USAGE_SETTINGS_UPGRADE_BANNER",
            "GEMINI_USAGE_SETTINGS_AI_CREDITS_UPSELL_CARD",
            "GEMINI_USAGE_SETTINGS_UPGRADE_AND_CREDITS_BANNER"
          ]
        }},
        workspaceRequest: {{
          recommendationsForSurfaceRequests: [
            {{
              recommendationSurface: {{ rpOnramp: "GEMINI_CHAT_USAGE_LIMITS_UPSELL", version: "1" }},
              maxRecommendationCount: 1
            }}
          ]
        }}
      }};
      const params = new URLSearchParams({{
        query_signature: {query_id_json},
        variables: JSON.stringify(vars)
      }});
      const resp = await fetch("/_/BardChatUi/graphql/schemas/GEMINI_WEB_GRAPHQL/executeQuery?" + params.toString(), {{
        credentials: "include",
        headers: {{ "Accept": "application/json" }}
      }});
      if (resp.status === 401 || resp.status === 403 || (resp.url && !resp.url.includes("gemini.google.com"))) {{
        send({{ kind: "signed_out", error: "HTTP " + resp.status }});
        return;
      }}
      const text = await resp.text();
      if (text.trimStart().startsWith("<")) {{
        send({{ kind: "signed_out", error: "HTML sign-in redirect" }});
        return;
      }}
      const idx = text.indexOf("[");
      const rawJson = idx >= 0 ? text.slice(idx) : text.replace(/^\)\]\}}'\s*/, "");
      let payloads = JSON.parse(rawJson);
      if (!Array.isArray(payloads)) payloads = [payloads];
      for (const p of payloads) {{
        const reason = p?.data?.viewer?.status?.rejectionReason;
        if (reason === "UNAUTHENTICATED") {{
          send({{ kind: "signed_out", error: "UNAUTHENTICATED" }});
          return;
        }}
        const info = findInfo(p?.data, 0);
        if (info) {{
          const pools = (info.pools || [])
            .filter((x) => x && typeof x.poolType === "string")
            .map((x) => ({{
              poolType: x.poolType,
              percentageUsed: typeof x.percentageUsed === "number" ? x.percentageUsed : null,
              windowRefreshesAt: x.gxu?.windowRefreshesAt || null
            }}));
          send({{
            kind: "ok",
            tier: typeof info.subscriptionTier === "string" ? info.subscriptionTier : "",
            pools
          }});
          return;
        }}
      }}
      const errMsg = payloads.find((p) => Array.isArray(p?.errors))?.errors?.[0]?.message || "";
      send({{ kind: "bad_query", error: errMsg || "No getUsageInfo in response" }});
    }} catch (e) {{
      send({{ kind: "error", error: String(e?.message || e) }});
    }}
  }})();
}})();"#
    )
}

pub fn format_reset_countdown(rfc3339: &str, now: DateTime<Utc>) -> Option<(String, String)> {
    let target = DateTime::parse_from_rfc3339(rfc3339.trim())
        .ok()?
        .with_timezone(&Utc);
    let secs = (target - now).num_seconds();
    if secs <= 0 {
        return Some(("soon".to_owned(), "Resets soon".to_owned()));
    }
    let total_mins = (secs + 59) / 60;
    let days = total_mins / (24 * 60);
    let hours = (total_mins % (24 * 60)) / 60;
    let mins = total_mins % 60;
    let short = if days > 0 {
        if hours > 0 {
            format!("{days}d {hours}h")
        } else {
            format!("{days}d")
        }
    } else if hours > 0 {
        if mins > 0 {
            format!("{hours}h {mins}m")
        } else {
            format!("{hours}h")
        }
    } else {
        format!("{}m", mins.max(1))
    };
    let status = format!("Resets in {short}");
    Some((short, status))
}

pub fn normalize_tier_label(raw: &str) -> Option<String> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    let upper = t.to_ascii_uppercase();
    let pretty = if upper.contains("ULTRA") || upper == "TIER2" {
        "AI Ultra"
    } else if upper.contains("PRO") || upper == "TIER1" {
        "AI Pro"
    } else if upper.contains("FREE") || upper == "TIER0" {
        "Free"
    } else {
        return Some(t.to_owned());
    };
    Some(pretty.to_owned())
}

fn build_snapshot_from_payload(
    payload: JsCallbackPayload,
    now: DateTime<Utc>,
) -> Result<QuotaSnapshot, String> {
    let make_window = |pool_type: &str, role: &str, mins: u32| -> Option<QuotaWindow> {
        let p = payload.pools.iter().find(|x| x.pool_type == pool_type)?;
        let frac = p.percentage_used?;
        if !frac.is_finite() || frac < 0.0 {
            return None;
        }
        let used = (frac * 100.0).clamp(0.0, 100.0);
        let rem = (100.0 - used).clamp(0.0, 100.0);
        let (resets_in, status_text) = p
            .window_refreshes_at
            .as_deref()
            .and_then(|ts| format_reset_countdown(ts, now))
            .map(|(short, st)| (Some(short), st))
            .unwrap_or_else(|| (None, "Active".to_owned()));
        Some(QuotaWindow {
            window_role: Some(role.to_owned()),
            window_minutes: Some(mins),
            remaining_percent: (rem * 10.0).round() / 10.0,
            used_percent: (used * 10.0).round() / 10.0,
            status_text,
            resets_in,
        })
    };

    let five_hour = make_window("GXU_FIVE_HOURLY", "five_hour", 300);
    let weekly = make_window("GXU_WEEKLY", "weekly", 10_080);

    if five_hour.is_none() && weekly.is_none() {
        return Err("Google account reported no Gemini usage limit pools.".to_owned());
    }

    mark_session_configured();
    let plan = normalize_tier_label(&payload.tier).or_else(|| Some("Google Web".to_owned()));

    Ok(QuotaSnapshot {
        provider: storage::PROVIDER_GEMINIWEB.to_owned(),
        source: SOURCE_ID.to_owned(),
        agy_binary: USAGE_LOGIN_URL.to_owned(),
        cli_version: None,
        balance: None,
        account: None,
        plan,
        fetched_at: now.to_rfc3339(),
        anonymous_since: None,
        cached: false,
        groups: vec![QuotaGroup {
            pool_id: Some("gemini_web".to_owned()),
            name: "GEMINI APP".to_owned(),
            models: vec!["gemini.google.com".to_owned()],
            five_hour,
            weekly,
        }],
    })
}

fn run_single_ephemeral_query(
    app: &AppHandle,
    query_id: &str,
    timeout: Duration,
) -> Result<JsCallbackPayload, String> {
    let seq = EPHEMERAL_SEQ.fetch_add(1, Ordering::Relaxed);
    let label = format!("gemini-ephemeral-{seq}");
    let script = build_ephemeral_fetch_script(query_id);
    let (tx, rx) = mpsc::sync_channel::<Result<JsCallbackPayload, String>>(1);
    let fired = Arc::new(AtomicBool::new(false));

    let robots_url: url::Url = ROBOTS_URL
        .parse()
        .map_err(|e| format!("Invalid URL: {e}"))?;

    let tx_nav = tx.clone();
    let script_for_load = script;
    let fired_for_load = fired;
    let app_for_build = app.clone();
    let label_for_build = label.clone();

    let (build_tx, build_rx) = mpsc::sync_channel::<Result<(), String>>(1);
    let _ = app.run_on_main_thread(move || {
        let res = WebviewWindowBuilder::new(
            &app_for_build,
            &label_for_build,
            WebviewUrl::External(robots_url),
        )
        .title("VibeBar Gemini Probe")
        .inner_size(320.0, 240.0)
        .visible(false)
        .focused(false)
        .skip_taskbar(true)
        .decorations(false)
        .on_navigation(move |url| {
            if url.host_str() == Some(CALLBACK_HOST) {
                let decoded = url
                    .query_pairs()
                    .find(|(k, _)| k == "p")
                    .map(|(_, v)| v.into_owned());
                if let Some(json_str) = decoded {
                    let parsed = serde_json::from_str::<JsCallbackPayload>(&json_str)
                        .map_err(|e| format!("Malformed Gemini callback JSON: {e}"));
                    let _ = tx_nav.try_send(parsed);
                } else {
                    let _ = tx_nav.try_send(Err("Empty Gemini callback payload".to_owned()));
                }
                return false;
            }
            true
        })
        .on_page_load(move |win, payload| {
            if payload.event() == PageLoadEvent::Finished
                && !fired_for_load.swap(true, Ordering::SeqCst)
            {
                let _ = win.eval(script_for_load.clone());
            }
        })
        .build()
        .map(|_| ())
        .map_err(|e| format!("Failed to create ephemeral WebView: {e}"));
        let _ = build_tx.try_send(res);
    });

    match build_rx.recv_timeout(Duration::from_secs(5)) {
        Ok(Ok(())) => {}
        Ok(Err(e)) => return Err(e),
        Err(_) => return Err("Timed out initializing ephemeral WebView".to_owned()),
    }

    let outcome = rx
        .recv_timeout(timeout)
        .map_err(|_| "Timed out querying Gemini usage limits".to_owned())
        .and_then(|r| r);

    // Guarantee immediate destruction of the ephemeral WebView process (0 MB idle).
    let app_for_destroy = app.clone();
    let label_for_destroy = label;
    let _ = app.run_on_main_thread(move || {
        if let Some(win) = app_for_destroy.get_webview_window(&label_for_destroy) {
            let _ = win.destroy();
        }
    });

    outcome
}

pub fn fetch_live_quota(app: &AppHandle, timeout: Duration) -> Result<QuotaSnapshot, String> {
    let _guard = FETCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let current_id = load_cached_query_id();
    let first = run_single_ephemeral_query(app, &current_id, timeout)?;

    let final_payload = match first.kind.as_str() {
        "ok" => first,
        "signed_out" => {
            let _ = fs::remove_file(marker_path());
            return Err(
                "Not signed in to Gemini Web. Click Sign In to log in once inside VibeBar."
                    .to_owned(),
            );
        }
        "bad_query" => {
            if let Some(fresh_id) = discover_latest_query_id_blocking() {
                if fresh_id != current_id {
                    save_cached_query_id(&fresh_id);
                    let retry = run_single_ephemeral_query(app, &fresh_id, timeout)?;
                    if retry.kind == "ok" {
                        retry
                    } else if retry.kind == "signed_out" {
                        let _ = fs::remove_file(marker_path());
                        return Err(
                            "Not signed in to Gemini Web. Click Sign In to log in once inside VibeBar."
                                .to_owned(),
                        );
                    } else {
                        return Err(format!("Gemini usage query failed: {}", retry.error));
                    }
                } else {
                    return Err(format!("Gemini usage query failed: {}", first.error));
                }
            } else {
                return Err(format!("Gemini usage query failed: {}", first.error));
            }
        }
        _ => return Err(format!("Gemini usage query error: {}", first.error)),
    };

    build_snapshot_from_payload(final_payload, Utc::now())
}

/// Open an interactive WebView2 login window at `https://gemini.google.com/usage`.
/// When closed by the user, `on_closed` fires so VibeBar automatically refreshes `geminiweb`!
pub fn open_login_window<F>(app: &AppHandle, on_closed: F) -> Result<(), String>
where
    F: Fn() + Send + Sync + 'static,
{
    if let Some(existing) = app.get_webview_window(LOGIN_WINDOW_LABEL) {
        let _ = existing.show();
        let _ = existing.set_focus();
        return Ok(());
    }

    let login_url: url::Url = USAGE_LOGIN_URL
        .parse()
        .map_err(|e| format!("Invalid login URL: {e}"))?;
    let app_clone = app.clone();
    let on_closed = Arc::new(on_closed);

    app.run_on_main_thread(move || {
        if let Ok(win) = WebviewWindowBuilder::new(
            &app_clone,
            LOGIN_WINDOW_LABEL,
            WebviewUrl::External(login_url),
        )
        .title("Sign in to Google Gemini (Close window after Usage limits appear)")
        .inner_size(960.0, 700.0)
        .center()
        .resizable(true)
        .decorations(true)
        .visible(true)
        .focused(true)
        .build()
        {
            let cb = on_closed.clone();
            win.on_window_event(move |ev| {
                if matches!(ev, tauri::WindowEvent::Destroyed) {
                    cb();
                }
            });
        }
    })
    .map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use chrono::TimeZone;

    #[test]
    fn extracts_usage_page_query_id_from_relay_bundle() {
        let sample = r#"e.exports={id:"2/5lDNmBrHIZkSoin7wYb4bP/STTnKMgWgTsrorauoKeg=",metadata:{},name:"UsagePageQuery"}"#;
        assert_eq!(
            extract_query_id_from_bundle(sample).as_deref(),
            Some("2/5lDNmBrHIZkSoin7wYb4bP/STTnKMgWgTsrorauoKeg=")
        );
    }

    #[test]
    fn builds_snapshot_with_five_hour_and_weekly_windows_and_tier() {
        let now = Utc.with_ymd_and_hms(2026, 12, 27, 8, 0, 0).unwrap();
        let payload = JsCallbackPayload {
            kind: "ok".to_owned(),
            tier: "ULTRA".to_owned(),
            pools: vec![
                JsPool {
                    pool_type: "GXU_FIVE_HOURLY".to_owned(),
                    percentage_used: Some(0.55),
                    window_refreshes_at: Some("2026-12-27T10:30:00Z".to_owned()),
                },
                JsPool {
                    pool_type: "GXU_WEEKLY".to_owned(),
                    percentage_used: Some(0.03),
                    window_refreshes_at: Some("2026-12-29T14:00:00Z".to_owned()),
                },
            ],
            error: String::new(),
        };

        let snap = build_snapshot_from_payload(payload, now).unwrap();
        assert_eq!(snap.plan.as_deref(), Some("AI Ultra"));
        assert_eq!(snap.groups.len(), 1);
        let g = &snap.groups[0];
        let fh = g.five_hour.as_ref().unwrap();
        assert_eq!(fh.remaining_percent, 45.0);
        assert_eq!(fh.used_percent, 55.0);
        assert_eq!(fh.resets_in.as_deref(), Some("2h 30m"));

        let wk = g.weekly.as_ref().unwrap();
        assert_eq!(wk.remaining_percent, 97.0);
        assert_eq!(wk.used_percent, 3.0);
        assert_eq!(wk.resets_in.as_deref(), Some("2d 6h"));
    }
}
