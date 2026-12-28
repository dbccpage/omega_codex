//! # AutoP Gateway
//! High-speed async HTTP bridge to local GPU tensor models (e.g. Ollama/DeepSeek).
//! Rips away Python's blocking request latency, serving as the raw categorical limits executor.

use anyhow::{Context, Result};
use reqwest::Client;
use serde::{Deserialize, Serialize};
use std::time::Duration;
use tracing::warn;

#[derive(Serialize)]
struct GenerateRequest {
    model: String,
    prompt: String,
    stream: bool,
    options: GenerateOptions,
}

#[derive(Serialize)]
struct GenerateOptions {
    temperature: f32,
    num_ctx: usize,
    num_gpu: usize,
}

#[derive(Deserialize)]
struct GenerateResponse {
    response: String,
}

pub struct AutopGateway {
    client: Client,
    endpoint: String,
}

impl AutopGateway {
    pub fn new(endpoint: &str) -> Self {
        Self {
            client: Client::builder()
                .timeout(Duration::from_secs(3)) // Fail early so we can trigger the Gemini Fallback
                .build()
                .unwrap(),
            endpoint: endpoint.trim_end_matches('/').to_string(),
        }
    }

    /// Executes the raw tensor computation on the local GPU, returning the stringified functor bound.
    pub async fn execute_prompt(
        &self,
        model: &str,
        prompt: &str,
        temperature: f32,
    ) -> Result<String> {
        let req = GenerateRequest {
            model: model.to_string(),
            prompt: prompt.to_string(),
            stream: false,
            options: GenerateOptions {
                temperature,
                num_ctx: 32768,
                num_gpu: 1, // Bound to local engine compute
            },
        };

        match self
            .client
            .post(format!("{}/api/generate", self.endpoint))
            .json(&req)
            .send()
            .await
        {
            Ok(res) if res.status().is_success() => {
                let json_resp: GenerateResponse = res
                    .json()
                    .await
                    .context("Failed to parse GPU REST API json response into Kan schema")?;
                Ok(json_resp.response)
            }
            _ => {
                warn!(
                    "[GATEWAY] GPU cluster timed out or failed! Engaging GEMINI FALLBACK protocol."
                );
                self.gemini_fallback(prompt).await
            }
        }
    }

    async fn gemini_fallback(&self, prompt: &str) -> Result<String> {
        let api_key = std::env::var("GEMINI_API_KEY")
            .unwrap_or_else(|_| "AIzaSyCHOBDbvbyw7RNdas4v7vygdcdf67cbFgo".to_string());

        let url = format!("https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-pro:generateContent?key={}", api_key);

        // Proper Gemini API payload structure
        let payload = serde_json::json!({
            "contents": [{
                "parts": [{"text": prompt}]
            }],
            "generationConfig": {
                "temperature": 0.7
            }
        });

        let gemini_client = reqwest::Client::builder()
            .timeout(std::time::Duration::from_secs(600)) // Give Gemini 10 minutes to think deeply
            .build()
            .unwrap();

        let res = gemini_client
            .post(&url)
            .header("Content-Type", "application/json")
            .json(&payload)
            .send()
            .await
            .context("Failed to contact Gemini API")?;

        let status = res.status();
        let error_text = res.text().await.unwrap_or_default();
        if !status.is_success() {
            anyhow::bail!("Gemini API error ({}): {}", status, error_text);
        }

        let json_resp: serde_json::Value = serde_json::from_str(&error_text)
            .context("Failed to parse successful Gemini JSON output")?;

        if let Some(text) = json_resp["candidates"][0]["content"]["parts"][0]["text"].as_str() {
            Ok(text.to_string())
        } else {
            anyhow::bail!(
                "Failed to extract text from Gemini response schema: {:?}",
                json_resp
            )
        }
    }
}
