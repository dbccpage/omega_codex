//! The work lane: host-funded Anthropic calls for real work.
//!
//! A workbench call may ask for `provider: "anthropic"`. It is served only when
//! the host has switched work mode on, the signed-in user is on the allowlist,
//! the host holds an Anthropic key, the model is priced in the catalog and the
//! day's spend cap has room (see [`crate::policy::Ledger`]). This module holds
//! the data and the small pieces around the single provider call site
//! (`woland::providers::anthropic::transport`): the price catalog, the
//! request the turn becomes, a sink that keeps no raw reply, and a client
//! wrapper that scrubs the key from anything the provider sends back.
//!
//! Prices are integer micro-USD per million tokens, kept in
//! `catalog/work_prices.v1.json`. There are no floats. AuthorityEffect: None.

use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use woland::providers::anthropic::raw_store::{PersistedRaw, RawReplySink};
use woland::providers::anthropic::request::MessagesRequest;
use woland::providers::budget::{PriceTable, PricingObservation};
use woland::providers::transport::{HttpClient, HttpReply};
use woland::providers::Refusal;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// One copy, owned by `symbol_game_runtime/src/catalog/`.
pub const PRICES_JSON: &str = symbol_game_runtime::catalog::WORK_PRICES_JSON;
pub const PRICES_SCHEMA: &str = "omega.pfp.work-prices.v1";

/// `PFP_WORK_MODEL` default.
pub const DEFAULT_WORK_MODEL: &str = "claude-sonnet-5-5";
/// One call's reply bound; the same bound as every other workbench call.
pub const WORK_MAX_TOKENS: u64 = 2048;
/// One US cent in micro-USD. `PFP_WORK_CENTS_PER_DAY` is in cents.
pub const MICRO_USD_PER_CENT: u64 = 10_000;
/// The name the in-memory sink is given; nothing is written anywhere.
pub const RAW_NAME: &str = "pfp-work-call";

/// The price catalog, parsed once.
#[derive(Debug, Clone)]
pub struct WorkPrices {
    table: PriceTable,
    models: Vec<String>,
}

impl WorkPrices {
    pub fn embedded() -> Result<Self, String> {
        Self::from_json(PRICES_JSON)
    }

    pub fn from_json(text: &str) -> Result<Self, String> {
        let v: Value = serde_json::from_str(text)
            .map_err(|e| format!("work price catalog is not JSON: {e}"))?;
        if v["schema_version"] != json!(PRICES_SCHEMA) || v["authority_effect"] != json!("None") {
            return Err(format!(
                "work price catalog must carry schema {PRICES_SCHEMA} and authority_effect None"
            ));
        }
        let rows = v["observations"]
            .as_array()
            .ok_or("work price catalog needs an observations array")?;
        let mut models = Vec::new();
        let mut observations = Vec::new();
        for row in rows {
            let o = PricingObservation::from_json(row)
                .map_err(|r| format!("{}: {}", r.code, r.message))?;
            let id = row["model_deployment_id"]
                .as_str()
                .unwrap_or_default()
                .to_owned();
            if !models.contains(&id) {
                models.push(id);
            }
            observations.push(o);
        }
        let table =
            PriceTable::new(observations).map_err(|r| format!("{}: {}", r.code, r.message))?;
        Ok(Self { table, models })
    }

    pub fn table(&self) -> &PriceTable {
        &self.table
    }

    /// Whether the catalog lists this model at all (staleness is checked when it is quoted).
    pub fn lists(&self, model: &str) -> bool {
        self.models.iter().any(|m| m == model)
    }

    pub fn models(&self) -> &[String] {
        &self.models
    }
}

/// `2026-11-06T12:00:00.000000Z`: the form the price table reads, from Unix seconds.
pub fn price_time(secs: u64) -> Value {
    let plain = crate::policy::rfc3339_utc(secs);
    Value::String(format!("{}.000000Z", plain.trim_end_matches('Z')))
}

/// The Messages request a prepared turn becomes: its system text, its user
/// text as the one message, no tools, no advisor, no code execution.
pub fn messages_request(turn: &PreparedTaskTurn, model: &str) -> MessagesRequest {
    messages_request_text(&turn.system, &turn.user, model)
}

/// The same request from the two texts.
pub fn messages_request_text(system: &str, user: &str, model: &str) -> MessagesRequest {
    MessagesRequest {
        model: model.to_owned(),
        max_tokens: WORK_MAX_TOKENS,
        system: Some(system.to_owned()),
        messages: vec![json!({"role": "user", "content": user})],
        advisor: None,
        code_execution: None,
        custom_tools: Vec::new(),
        container: None,
        disable_parallel_tool_use: false,
        output_config: None,
    }
}

/// Keeps no reply: the engine holds a reply only in the run it belongs to. The
/// transport persists every reply before parsing it; here that means counting it.
pub struct DiscardSink;

impl RawReplySink for DiscardSink {
    fn persist(&mut self, _name: &str, bytes: &[u8]) -> Result<PersistedRaw, Refusal> {
        Ok(PersistedRaw {
            path: PathBuf::new(),
            sha256: format!("sha256:{}", hex::encode(Sha256::digest(bytes))),
            bytes: bytes.len(),
        })
    }
}

/// Wraps the HTTP client so the credential it carries can never come back out.
/// It remembers the value of any `x-api-key` or `Authorization` header it is
/// asked to send and replaces that text in the reply body with `[redacted]`
/// before the reply goes anywhere (error bodies included).
pub struct RedactingClient<C: HttpClient> {
    inner: C,
}

pub const REDACTED: &str = "[redacted]";

impl<C: HttpClient> RedactingClient<C> {
    pub fn new(inner: C) -> Self {
        Self { inner }
    }
}

fn secrets_in(headers: &BTreeMap<String, String>) -> Vec<String> {
    headers
        .iter()
        .filter(|(k, _)| {
            k.eq_ignore_ascii_case("x-api-key") || k.eq_ignore_ascii_case("authorization")
        })
        .flat_map(|(_, v)| {
            let bare = v.strip_prefix("Bearer ").unwrap_or(v).to_owned();
            [v.clone(), bare]
        })
        .filter(|s| s.len() >= 8)
        .collect()
}

fn scrub(body: Vec<u8>, secrets: &[String]) -> Vec<u8> {
    let mut out = body;
    for s in secrets {
        let needle = s.as_bytes();
        let mut i = 0;
        let mut next = Vec::with_capacity(out.len());
        while i < out.len() {
            if out[i..].starts_with(needle) {
                next.extend_from_slice(REDACTED.as_bytes());
                i += needle.len();
            } else {
                next.push(out[i]);
                i += 1;
            }
        }
        out = next;
    }
    out
}

impl<C: HttpClient> HttpClient for RedactingClient<C> {
    fn post(
        &mut self,
        url: &str,
        headers: &BTreeMap<String, String>,
        body: &Value,
        max_reply_bytes: usize,
    ) -> Result<Vec<u8>, Refusal> {
        let secrets = secrets_in(headers);
        self.inner
            .post(url, headers, body, max_reply_bytes)
            .map(|b| scrub(b, &secrets))
    }

    fn post_with_status(
        &mut self,
        url: &str,
        headers: &BTreeMap<String, String>,
        body: &Value,
        max_reply_bytes: usize,
    ) -> Result<HttpReply, Refusal> {
        let secrets = secrets_in(headers);
        self.inner
            .post_with_status(url, headers, body, max_reply_bytes)
            .map(|r| HttpReply {
                body: scrub(r.body, &secrets),
                ..r
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_embedded_catalog_parses_and_lists_the_default_model() {
        let p = WorkPrices::embedded().unwrap();
        assert!(p.lists(DEFAULT_WORK_MODEL));
        assert!(!p.lists("claude-unlisted-9"));
        assert_eq!(p.models().len(), 3);
    }

    #[test]
    fn the_catalog_holds_integers_only() {
        let v: Value = serde_json::from_str(PRICES_JSON).unwrap();
        for row in v["observations"].as_array().unwrap() {
            assert!(row["input_microusd_per_mtok"].is_u64());
            assert!(row["output_microusd_per_mtok"].is_u64());
        }
    }

    #[test]
    fn a_catalog_with_a_wrong_schema_or_a_bad_price_is_refused() {
        assert!(WorkPrices::from_json("{}").is_err());
        let bad = PRICES_JSON.replace(
            "\"input_microusd_per_mtok\": 2000000",
            "\"input_microusd_per_mtok\": -1",
        );
        assert!(WorkPrices::from_json(&bad).is_err());
    }

    #[test]
    fn price_time_is_the_form_the_price_table_reads() {
        assert_eq!(price_time(0), json!("1970-01-01T00:00:00.000000Z"));
    }

    #[test]
    fn scrub_replaces_every_copy_of_a_secret() {
        let out = scrub(
            b"a sk-ant-SECRET-1234 b sk-ant-SECRET-1234".to_vec(),
            &["sk-ant-SECRET-1234".to_owned()],
        );
        assert_eq!(String::from_utf8(out).unwrap(), "a [redacted] b [redacted]");
    }
}
