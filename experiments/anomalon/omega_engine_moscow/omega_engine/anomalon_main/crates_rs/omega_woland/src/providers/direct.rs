//! Direct OpenAI-compatible chat transport for OpenAI, Groq and Cerebras.
//!
//! AuthorityEffect: None. The body carries no OpenRouter fields (`usage`,
//! `provider`, `grammar`) and sends `max_completion_tokens`, which all three
//! routers accept and OpenAI reasoning models require. A request this transport
//! cannot express is refused, never silently reduced.
use crate::providers::credentials::{trim_python, ApiKey};
use crate::providers::request::{CandidateRequest, ChatMessage};
use crate::providers::transport::{HttpClient, HttpReply, MAX_REPLY_BYTES};
use crate::providers::Refusal;
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// The routers this transport reaches directly, each with its own key variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DirectRouter {
    OpenAi,
    Groq,
    Cerebras,
}

impl DirectRouter {
    pub fn id(self) -> &'static str {
        match self {
            Self::OpenAi => "openai",
            Self::Groq => "groq",
            Self::Cerebras => "cerebras",
        }
    }

    pub fn url(self) -> &'static str {
        match self {
            Self::OpenAi => "https://api.openai.com/v1/chat/completions",
            Self::Groq => "https://api.groq.com/openai/v1/chat/completions",
            Self::Cerebras => "https://api.cerebras.ai/v1/chat/completions",
        }
    }

    pub fn key_name(self) -> &'static str {
        match self {
            Self::OpenAi => "OPENAI_API_KEY",
            Self::Groq => "GROQ_API_KEY",
            Self::Cerebras => "CEREBRAS_API_KEY",
        }
    }

    pub fn from_id(id: &str) -> Result<Self, Refusal> {
        match id {
            "openai" => Ok(Self::OpenAi),
            "groq" => Ok(Self::Groq),
            "cerebras" => Ok(Self::Cerebras),
            _ => Err(Refusal::new(
                "ROUTER_UNKNOWN",
                format!("no direct router named {id:?}"),
            )),
        }
    }
}

/// Reasoning effort values the direct body accepts.
pub const REASONING_EFFORTS: [&str; 6] = ["none", "minimal", "low", "medium", "high", "xhigh"];

/// The chat-completions body for a direct router.
pub fn build_direct_body(
    request: &CandidateRequest,
    model: &str,
    max_completion_tokens: u64,
) -> Result<Value, Refusal> {
    if trim_python(model).is_empty() {
        return Err(Refusal::new("PROVIDER_CONFIG_INVALID", "model required"));
    }
    if max_completion_tokens == 0 {
        return Err(Refusal::new(
            "PROVIDER_CONFIG_INVALID",
            "max_completion_tokens must be >= 1",
        ));
    }
    let messages = if request.messages.is_empty() {
        vec![
            ChatMessage::new("system".into(), request.system.clone())?,
            ChatMessage::new("user".into(), request.user.clone())?,
        ]
    } else {
        request.messages.clone()
    };
    let mut body = json!({
        "model": model,
        "messages": messages,
        "max_completion_tokens": max_completion_tokens,
    });
    if let Some(decoding) = &request.decoding {
        if decoding.grammar.is_some() {
            return Err(Refusal::new(
                "PROVIDER_CONFIG_INVALID",
                "grammar decoding is not supported by direct routers",
            ));
        }
        if let Some(effort) = &decoding.reasoning_effort {
            if !REASONING_EFFORTS.contains(&effort.as_str()) {
                return Err(Refusal::new(
                    "PROVIDER_CONFIG_INVALID",
                    format!("reasoning_effort {effort} is not one of {REASONING_EFFORTS:?}"),
                ));
            }
        }
        for (field, value) in [
            ("reasoning_effort", decoding.reasoning_effort.clone().map(Value::String)),
            ("seed", decoding.seed.map(Value::from)),
            ("temperature", decoding.temperature.clone().map(Value::Number)),
            ("top_p", decoding.top_p.clone().map(Value::Number)),
            ("response_format", decoding.response_format.clone()),
            ("logit_bias", decoding.logit_bias.as_ref().map(|v| json!(v))),
        ] {
            if let Some(value) = value {
                body[field] = value;
            }
        }
    }
    Ok(body)
}

/// One direct router, its key and an injected HTTP client.
pub struct DirectTransport<C: HttpClient> {
    router: DirectRouter,
    key: ApiKey,
    client: C,
}

impl<C: HttpClient> DirectTransport<C> {
    pub fn new(router: DirectRouter, key: ApiKey, client: C) -> Self {
        Self {
            router,
            key,
            client,
        }
    }

    pub fn router(&self) -> DirectRouter {
        self.router
    }

    pub fn client(&self) -> &C {
        &self.client
    }

    /// Send one request and keep the bounded reply with its status, success or not.
    pub fn send_with_status(
        &mut self,
        model: &str,
        request: &CandidateRequest,
        max_completion_tokens: u64,
    ) -> Result<HttpReply, Refusal> {
        let body = build_direct_body(request, model, max_completion_tokens)?;
        let headers = BTreeMap::from([
            ("Authorization".to_string(), self.key.bearer()),
            ("Content-Type".to_string(), "application/json".to_string()),
        ]);
        self.client
            .post_with_status(self.router.url(), &headers, &body, MAX_REPLY_BYTES)
    }
}
