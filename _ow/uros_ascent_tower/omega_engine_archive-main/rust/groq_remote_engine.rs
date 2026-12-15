//! Groq Remote Engine — Pure Rust OpenAI-compatible LLM client.
//!
//! Calls Groq's API via `reqwest` for multi-call agentic workflows.
//! No Python bridge needed — just HTTP POST with JSON.
//!
//! ## Architecture
//!
//! ```text
//! GroqClient::call(prompt) → GroqResponse { content, model, usage }
//! GroqClient::call_cot(phase_prompts) → Vec<GroqResponse>
//! ```
//!
//! The `call_cot` method implements Chain-of-Verification:
//! each call can reference the output of the previous call.

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A single message in the Groq chat format.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChatMessage {
    pub role: String,
    pub content: String,
}

/// Request body for Groq's OpenAI-compatible chat endpoint.
#[derive(Debug, Clone, Serialize)]
pub struct GroqRequest {
    pub model: String,
    pub messages: Vec<ChatMessage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_completion_tokens: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub top_p: Option<f64>,
}

/// Token usage from Groq response.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GroqUsage {
    #[serde(default)]
    pub prompt_tokens: u32,
    #[serde(default)]
    pub completion_tokens: u32,
    #[serde(default)]
    pub total_tokens: u32,
}

/// A choice from Groq's response.
#[derive(Debug, Clone, Deserialize)]
pub struct GroqChoice {
    pub message: ChatMessage,
    #[serde(default)]
    pub finish_reason: Option<String>,
}

/// Raw response from Groq API.
#[derive(Debug, Clone, Deserialize)]
pub struct GroqApiResponse {
    #[serde(default)]
    pub choices: Vec<GroqChoice>,
    #[serde(default)]
    pub model: String,
    #[serde(default)]
    pub usage: Option<GroqUsage>,
}

/// Cleaned response for pipeline consumption.
#[derive(Debug, Clone, Serialize)]
pub struct GroqResponse {
    /// The LLM's text output.
    pub content: String,
    /// Model used.
    pub model: String,
    /// Token usage.
    pub usage: GroqUsage,
    /// Call index in multi-call sequence (0-based).
    pub call_index: usize,
    /// The prompt that produced this response.
    pub prompt: String,
}

/// Error type for Groq operations.
#[derive(Debug, thiserror::Error)]
pub enum GroqError {
    #[error("HTTP error: {0}")]
    Http(String),
    #[error("API error: {status} — {body}")]
    Api { status: u16, body: String },
    #[error("JSON parse error: {0}")]
    Json(String),
    #[error("No response content")]
    EmptyResponse,
    #[error("Missing API key")]
    MissingKey,
}

// ============================================================================
// Client
// ============================================================================

/// Groq LLM client — pure Rust, no streaming (simpler for pipeline ingestion).
pub struct GroqClient {
    api_key: String,
    model: String,
    base_url: String,
    temperature: f64,
    max_tokens: u32,
}

impl GroqClient {
    /// Create a new client from API key and model name.
    pub fn new(api_key: String, model: String) -> Self {
        Self {
            api_key,
            model,
            base_url: "https://api.groq.com/openai/v1/chat/completions".to_string(),
            temperature: 0.6,
            max_tokens: 4096,
        }
    }

    /// Create from environment variables.
    ///
    /// Reads GROQ_API_KEY from .env file or environment.
    pub fn from_env(model: &str) -> Result<Self, GroqError> {
        // Try dotenv first, fall back to env
        let _ = dotenvy::dotenv();
        let api_key = std::env::var("GROQ_API_KEY").map_err(|_| GroqError::MissingKey)?;
        Ok(Self::new(api_key, model.to_string()))
    }

    /// Set temperature (0.0–2.0).
    pub fn with_temperature(mut self, temp: f64) -> Self {
        self.temperature = temp;
        self
    }

    /// Set max completion tokens.
    pub fn with_max_tokens(mut self, max: u32) -> Self {
        self.max_tokens = max;
        self
    }

    /// Single call to Groq API. Returns full response.
    pub async fn call(&self, prompt: &str) -> Result<GroqResponse, GroqError> {
        self.call_with_history(&[], prompt, 0).await
    }

    /// Call with conversation history (for multi-turn).
    pub async fn call_with_history(
        &self,
        history: &[ChatMessage],
        prompt: &str,
        call_index: usize,
    ) -> Result<GroqResponse, GroqError> {
        let mut messages: Vec<ChatMessage> = history.to_vec();
        messages.push(ChatMessage {
            role: "user".to_string(),
            content: prompt.to_string(),
        });

        let request = GroqRequest {
            model: self.model.clone(),
            messages,
            temperature: Some(self.temperature),
            max_completion_tokens: Some(self.max_tokens),
            top_p: Some(0.95),
        };

        let client = reqwest::Client::new();
        let response = client
            .post(&self.base_url)
            .header("Authorization", format!("Bearer {}", self.api_key))
            .header("Content-Type", "application/json")
            .json(&request)
            .send()
            .await
            .map_err(|e| GroqError::Http(e.to_string()))?;

        let status = response.status().as_u16();
        let body = response
            .text()
            .await
            .map_err(|e| GroqError::Http(e.to_string()))?;

        if status != 200 {
            return Err(GroqError::Api { status, body });
        }

        let api_response: GroqApiResponse = serde_json::from_str(&body)
            .map_err(|e| GroqError::Json(format!("{}: {}", e, &body[..200.min(body.len())])))?;

        let content = api_response
            .choices
            .first()
            .map(|c| c.message.content.clone())
            .ok_or(GroqError::EmptyResponse)?;

        Ok(GroqResponse {
            content,
            model: api_response.model,
            usage: api_response.usage.unwrap_or_default(),
            call_index,
            prompt: prompt.to_string(),
        })
    }

    /// Multi-call Chain-of-Verification workflow.
    ///
    /// Each phase prompt can include `{PREV_RESULT}` which gets replaced
    /// with the previous call's output.
    ///
    /// Returns all responses in order.
    pub async fn call_cot_chain(
        &self,
        phase_prompts: &[String],
    ) -> Result<Vec<GroqResponse>, GroqError> {
        let mut responses = Vec::new();
        let mut history: Vec<ChatMessage> = Vec::new();

        for (i, prompt_template) in phase_prompts.iter().enumerate() {
            // Replace {PREV_RESULT} with the previous response content
            let prompt = if i > 0 {
                let prev_content = &responses
                    .last()
                    .map(|r: &GroqResponse| r.content.clone())
                    .unwrap_or_default();
                prompt_template.replace("{PREV_RESULT}", prev_content)
            } else {
                prompt_template.clone()
            };

            let response = self.call_with_history(&history, &prompt, i).await?;

            // Add the exchange to history for context
            history.push(ChatMessage {
                role: "user".to_string(),
                content: prompt.clone(),
            });
            history.push(ChatMessage {
                role: "assistant".to_string(),
                content: response.content.clone(),
            });

            responses.push(response);
        }

        Ok(responses)
    }
}

/// Convert a sequence of GroqResponses into a CotRecord-compatible JSON string.
///
/// This bridges the remote LLM output into the omega engine pipeline format.
pub fn responses_to_cot_json(
    original_prompt: &str,
    responses: &[GroqResponse],
    final_answer: &str,
) -> String {
    let cot_steps: Vec<String> = responses.iter().map(|r| r.content.clone()).collect();

    let record = serde_json::json!({
        "obstructed_prompt": original_prompt,
        "cot_steps": cot_steps,
        "final_answer": final_answer,
    });

    serde_json::to_string(&record).unwrap_or_default()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_responses_to_cot_json() {
        let responses = vec![
            GroqResponse {
                content: "Step 1: analysis".to_string(),
                model: "test".to_string(),
                usage: GroqUsage::default(),
                call_index: 0,
                prompt: "phase 1".to_string(),
            },
            GroqResponse {
                content: "Step 2: verification".to_string(),
                model: "test".to_string(),
                usage: GroqUsage::default(),
                call_index: 1,
                prompt: "phase 2".to_string(),
            },
        ];

        let json = responses_to_cot_json("test prompt", &responses, "final");
        let parsed: serde_json::Value = serde_json::from_str(&json).unwrap();

        assert_eq!(parsed["obstructed_prompt"], "test prompt");
        assert_eq!(parsed["cot_steps"].as_array().unwrap().len(), 2);
        assert_eq!(parsed["final_answer"], "final");
    }
}
