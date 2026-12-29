//! One call to a free OpenRouter model through the repository's single call
//! site (`woland::providers::transport::OpenRouterTransport`), and the
//! PFP reply check. Paid models are refused before any request is built.
//! AuthorityEffect: None: whatever comes back is an untrusted proposal.

use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use woland::providers::anthropic::raw_store::RawReplySink;
use woland::providers::anthropic::request::MessagesRequest;
use woland::providers::anthropic::transport::{AnthropicMessagesTransport, SendError};
use woland::providers::budget::PriceTable;
use woland::providers::request::CandidateRequest;
use woland::providers::transport::{HttpClient, OpenRouterTransport};
use serde::Serialize;
use serde_json::{json, Value};

/// OpenRouter's router over free models only.
pub const DEFAULT_MODEL: &str = "openrouter/free";
pub const MAX_TOKENS: u64 = 2048;

/// A boxed HTTP client, so the server can swap the real one for a spy in tests
/// without changing the single call path in [`call`].
pub struct DynClient(pub Box<dyn HttpClient + Send>);

impl HttpClient for DynClient {
    fn post(
        &mut self,
        url: &str,
        headers: &std::collections::BTreeMap<String, String>,
        body: &Value,
        max_reply_bytes: usize,
    ) -> Result<Vec<u8>, woland::providers::Refusal> {
        self.0.post(url, headers, body, max_reply_bytes)
    }
    fn post_with_status(
        &mut self,
        url: &str,
        headers: &std::collections::BTreeMap<String, String>,
        body: &Value,
        max_reply_bytes: usize,
    ) -> Result<woland::providers::transport::HttpReply, woland::providers::Refusal>
    {
        self.0.post_with_status(url, headers, body, max_reply_bytes)
    }
}

/// Free means the OpenRouter `:free` variant, or the free-only router.
pub fn is_free(model: &str) -> bool {
    model == DEFAULT_MODEL
        || (model.ends_with(":free") && model.len() > 5 && !model.contains(char::is_whitespace))
}

#[derive(Debug, Clone, Serialize, Default)]
pub struct ModelOutcome {
    /// NOT_CALLED, REFUSED, HTTP_ERROR, NO_CONTENT, CHECKED, UNCHECKED
    pub status: String,
    pub model: String,
    pub served_by: Option<String>,
    pub http_status: Option<u16>,
    /// The answer string, when the reply passed the PFP binding check.
    pub answer: Option<String>,
    /// The raw message content, shown only when the check failed.
    pub raw_content: Option<String>,
    pub refusal: Option<Value>,
    /// Notes on any byte the engine changed before checking (none by default).
    pub normalization: Vec<String>,
    pub evidence: Option<Value>,
    /// Integer token counts the provider reported (`prompt_tokens`,
    /// `completion_tokens`, `total_tokens`), when it reported any.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub usage: Option<Value>,
    /// The message content of any reply that arrived, checked or not. Never
    /// serialized by `analyze`; the workbench `call` hands it back so the
    /// client can submit it to `check`.
    #[serde(skip)]
    pub content: Option<String>,
    /// Work lane only: micro-USD the provider's reported usage is worth at the
    /// catalog price. `None` when no usage was reported or it cannot be priced,
    /// in which case the ledger keeps the whole reservation.
    #[serde(skip)]
    pub cost_microusd: Option<u64>,
    /// The funding lane that paid for the call (`byok`, `sponsor_free`,
    /// `work_anthropic`), set by the guarded call path; absent when no call was
    /// attempted.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub funding_lane: Option<&'static str>,
    /// `openrouter` or `anthropic`, set with the lane.
    #[serde(skip)]
    pub provider: Option<&'static str>,
    /// Work lane only: micro-USD held against the cap before dispatch.
    #[serde(skip)]
    pub reserved_microusd: Option<u64>,
    /// Work lane only: micro-USD that stay charged after the reply.
    #[serde(skip)]
    pub settled_microusd: Option<u64>,
    pub authority_effect: &'static str,
}

/// What the ledger must record about one attempted provider call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dispatched {
    /// Nothing was sent: the call was refused or skipped before the request left.
    NotSent,
    /// The provider answered (any HTTP status): the call is spent.
    Answered,
    /// The request may have been served but no usable answer came back.
    OutcomeUnknown,
}

/// Status and code of a call whose request was (or may have been) sent and
/// whose outcome the engine cannot know.
pub const OUTCOME_UNKNOWN_STATUS: &str = "OUTCOME_UNKNOWN";
pub const OUTCOME_UNKNOWN_CODE: &str = "PFP_OUTCOME_UNKNOWN";

impl ModelOutcome {
    pub fn not_called(model: &str, why: &str) -> Self {
        Self::not_called_with(model, "NOT_CALLED", why)
    }
    /// No call was made, and `code` says why (a typed reason the caller can read).
    pub fn not_called_with(model: &str, code: &str, why: &str) -> Self {
        Self {
            status: "NOT_CALLED".into(),
            model: model.into(),
            refusal: Some(json!({"code": code, "message": why})),
            authority_effect: "None",
            ..Self::default()
        }
    }
    /// The request may have reached the provider; whether it was served, and
    /// what it cost, is not known. Never retried, never reported as REFUSED.
    pub fn outcome_unknown(model: &str, why: &str) -> Self {
        Self {
            status: OUTCOME_UNKNOWN_STATUS.into(),
            model: model.into(),
            refusal: Some(json!({"code": OUTCOME_UNKNOWN_CODE, "message": why})),
            authority_effect: "None",
            ..Self::default()
        }
    }
    /// How the ledger should settle the reservation behind this outcome.
    pub fn dispatched(&self) -> Dispatched {
        match self.status.as_str() {
            "NOT_CALLED" | "REFUSED" => Dispatched::NotSent,
            OUTCOME_UNKNOWN_STATUS => Dispatched::OutcomeUnknown,
            _ => Dispatched::Answered,
        }
    }
    fn refused(model: &str, code: &str, message: impl Into<String>) -> Self {
        Self {
            status: "REFUSED".into(),
            model: model.into(),
            refusal: Some(json!({"code": code, "message": message.into()})),
            authority_effect: "None",
            ..Self::default()
        }
    }
}

/// Models often wrap JSON in one outer code fence. Removing it is recorded.
fn strip_outer_fence(text: &str) -> Option<&str> {
    let t = text.trim();
    let body = t.strip_prefix("```")?.strip_suffix("```")?;
    let body = body.strip_prefix("json").unwrap_or(body);
    Some(body.trim())
}

/// Check message content against the prepared turn.
pub fn check_content(turn: &PreparedTaskTurn, model: &str, content: &str) -> ModelOutcome {
    let mut out = ModelOutcome {
        model: model.into(),
        authority_effect: "None",
        ..ModelOutcome::default()
    };
    let first = turn.check(content.as_bytes());
    let (result, bytes) = match first {
        Ok(a) => (Ok(a), content.as_bytes().to_vec()),
        Err(e) => match strip_outer_fence(content) {
            Some(inner) => match turn.check(inner.as_bytes()) {
                Ok(a) => {
                    out.normalization
                        .push("outer code fence removed before the PFP check".into());
                    (Ok(a), inner.as_bytes().to_vec())
                }
                Err(_) => (Err(e), content.as_bytes().to_vec()),
            },
            None => (Err(e), content.as_bytes().to_vec()),
        },
    };
    match result {
        Ok(answer) => {
            out.evidence = Some(turn.evidence(&bytes, &answer));
            out.answer = Some(answer);
            out.status = "CHECKED".into();
        }
        Err(r) => {
            out.status = "UNCHECKED".into();
            out.raw_content = Some(content.to_owned());
            out.refusal = Some(json!({"code": r.code, "message": r.message}));
        }
    }
    out
}

/// Send the prepared turn and check the reply.
pub fn call<C: HttpClient>(
    transport: &mut OpenRouterTransport<C>,
    model: &str,
    turn: &PreparedTaskTurn,
) -> ModelOutcome {
    if !is_free(model) {
        return ModelOutcome::refused(
            model,
            "PAID_MODEL_REFUSED",
            "the beta engine calls free models only (ids ending in :free, or openrouter/free)",
        );
    }
    let request = CandidateRequest {
        system: turn.system.clone(),
        user: turn.user.clone(),
        messages: vec![],
        decoding: None,
    };
    let reply = match transport.send_with_status(model, &request, MAX_TOKENS) {
        Ok(r) => r,
        // The transport reports every failure of the send itself (connect,
        // write, timeout waiting for the status line) as TRANSPORT_ERROR and
        // cannot tell "never left" from "left and was not answered". The
        // request may have been served, so it is outcome-unknown. Every other
        // code (bad config, body not built) was raised before anything was sent.
        Err(r) if r.code == TRANSPORT_ERROR => {
            return ModelOutcome::outcome_unknown(
                model,
                "the request was sent but no reply came back; the provider may have served it and its cost is unknown, so it is not retried",
            )
        }
        Err(r) => return ModelOutcome::refused(model, &r.code, r.message),
    };
    if reply.truncated.as_deref() == Some(TRANSPORT_ERROR) {
        // The status line arrived but the body read failed part way.
        let mut out = ModelOutcome::outcome_unknown(
            model,
            "the provider answered but the reply could not be read to the end; its outcome and cost are unknown, so it is not retried",
        );
        out.http_status = Some(reply.status);
        return out;
    }
    let body: Value = serde_json::from_slice(&reply.body).unwrap_or(Value::Null);
    let usage = usage_counts(&body);
    if !reply.is_success() || reply.truncated.is_some() {
        let message = body["error"]["message"]
            .as_str()
            .map(str::to_owned)
            .or_else(|| reply.truncated.clone())
            .unwrap_or_else(|| "provider returned an error".into());
        let mut out = ModelOutcome::refused(model, "PROVIDER_HTTP_ERROR", message);
        out.status = "HTTP_ERROR".into();
        out.http_status = Some(reply.status);
        out.usage = usage;
        return out;
    }
    let served_by = body["model"].as_str().map(str::to_owned);
    let Some(content) = body["choices"][0]["message"]["content"]
        .as_str()
        .filter(|c| !c.trim().is_empty())
    else {
        let mut out =
            ModelOutcome::refused(model, "PROVIDER_NO_CONTENT", "reply had no message content");
        out.status = "NO_CONTENT".into();
        out.http_status = Some(reply.status);
        out.served_by = served_by;
        out.usage = usage;
        return out;
    };
    let mut out = check_content(turn, model, content);
    out.http_status = Some(reply.status);
    out.served_by = served_by;
    out.usage = usage;
    out.content = Some(content.to_owned());
    out
}

/// Send the prepared turn to Anthropic through the repository's single call
/// site (`AnthropicMessagesTransport`) and check the reply like any other.
///
/// `ceiling_microusd` is the reservation the caller already holds; the
/// transport refuses, before any socket, a request whose worst case is above it
/// or whose model has no live price. A nothing-sent refusal is `NOT_CALLED`; a
/// send that may have reached Anthropic is outcome-unknown; a reply that
/// arrived is priced from its reported usage when that can be done exactly.
pub fn call_anthropic<C: HttpClient, S: RawReplySink>(
    transport: &mut AnthropicMessagesTransport<C, S>,
    request: &MessagesRequest,
    turn: &PreparedTaskTurn,
    prices: &PriceTable,
    at_utc: &Value,
    ceiling_microusd: u64,
    raw_name: &str,
) -> ModelOutcome {
    let model = request.model.as_str();
    let sent = match transport.send(request, raw_name, prices, at_utc, ceiling_microusd) {
        Ok(sent) => sent,
        Err(SendError::NotSent(r)) => return ModelOutcome::not_called_with(model, &r.code, &r.message),
        Err(SendError::OutcomeUnknown(_)) => {
            return ModelOutcome::outcome_unknown(
                model,
                "the request was sent but no usable reply came back; the provider may have served it and its cost is unknown, so it is not retried",
            )
        }
    };
    let response = match sent.parsed {
        Ok(r) => r,
        Err(r) => {
            // A reply arrived and was not a usable message. What it cost is not
            // known, so the caller keeps the whole reservation.
            let mut out = ModelOutcome::refused(model, "PROVIDER_HTTP_ERROR", r.message);
            out.status = "HTTP_ERROR".into();
            out.http_status = Some(sent.status);
            return out;
        }
    };
    let usage = json!({
        "prompt_tokens": response.usage.input_tokens,
        "completion_tokens": response.usage.output_tokens,
        "total_tokens": response.usage.input_tokens.saturating_add(response.usage.output_tokens),
    });
    let text = response.text();
    let served_by = Some(response.model.clone());
    if text.trim().is_empty() {
        let mut out =
            ModelOutcome::refused(model, "PROVIDER_NO_CONTENT", "reply had no message content");
        out.status = "NO_CONTENT".into();
        out.http_status = Some(sent.status);
        out.served_by = served_by;
        out.usage = Some(usage);
        out.cost_microusd = sent.metered_cost_microusd;
        return out;
    }
    let mut out = check_content(turn, model, &text);
    out.http_status = Some(sent.status);
    out.served_by = served_by;
    out.usage = Some(usage);
    out.content = Some(text);
    out.cost_microusd = sent.metered_cost_microusd;
    out
}

/// The transport's code for a failure of the exchange itself.
const TRANSPORT_ERROR: &str = "TRANSPORT_ERROR";

/// Integer token counts from the provider's `usage` object. Cost fields are
/// not copied: they are not integers.
fn usage_counts(body: &Value) -> Option<Value> {
    let usage = body.get("usage")?;
    let mut out = serde_json::Map::new();
    for name in ["prompt_tokens", "completion_tokens", "total_tokens"] {
        if let Some(n) = usage.get(name).and_then(Value::as_u64) {
            out.insert(name.to_owned(), json!(n));
        }
    }
    (!out.is_empty()).then_some(Value::Object(out))
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use woland::providers::transport::HttpReply;
    use woland::providers::Refusal;
    use std::collections::BTreeMap;

    pub struct Canned(pub u16, pub Value);
    impl HttpClient for Canned {
        fn post(
            &mut self,
            _: &str,
            _: &BTreeMap<String, String>,
            _: &Value,
            _: usize,
        ) -> Result<Vec<u8>, Refusal> {
            Ok(self.1.to_string().into_bytes())
        }
        fn post_with_status(
            &mut self,
            _: &str,
            _: &BTreeMap<String, String>,
            _: &Value,
            _: usize,
        ) -> Result<HttpReply, Refusal> {
            Ok(HttpReply {
                status: self.0,
                body: self.1.to_string().into_bytes(),
                truncated: None,
            })
        }
    }

    #[test]
    fn free_guard() {
        assert!(is_free("openrouter/free"));
        assert!(is_free("meta-llama/llama-3.3-70b-instruct:free"));
        assert!(!is_free("openai/gpt-5"));
        assert!(!is_free(":free"));
    }

    #[test]
    fn fence_is_removed_and_recorded() {
        assert_eq!(
            strip_outer_fence("```json\n{\"a\":1}\n```"),
            Some("{\"a\":1}")
        );
        assert_eq!(strip_outer_fence("{\"a\":1}"), None);
    }
}
