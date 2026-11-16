mod campaign;

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

enum Provider {
    Anthropic,
    OpenAi,
}

impl Provider {
    fn name(&self) -> &'static str {
        match self {
            Self::Anthropic => "anthropic",
            Self::OpenAi => "openai",
        }
    }

    fn key_name(&self) -> &'static str {
        match self {
            Self::Anthropic => "ANTHROPIC_API_KEY",
            Self::OpenAi => "OPENAI_API_KEY",
        }
    }

    fn endpoint(&self) -> &'static str {
        match self {
            Self::Anthropic => "https://api.anthropic.com/v1/messages",
            Self::OpenAi => "https://api.openai.com/v1/responses",
        }
    }

    fn request(&self, model: &str, scenario: &str, limit: u64, effort: &str) -> Value {
        match self {
            Self::Anthropic => json!({
                "model": model, "max_tokens": limit,
                "thinking": { "type": "adaptive" },
                "output_config": { "effort": effort },
                "stream": true,
                "messages": [{ "role": "user", "content": scenario }]
            }),
            Self::OpenAi => json!({
                "model": model, "input": scenario, "store": false,
                "max_output_tokens": limit, "reasoning": { "effort": effort }
            }),
        }
    }

    fn text_and_finish<'a>(&self, reply: &'a Value) -> (Vec<&'a str>, &'a str) {
        match self {
            Self::Anthropic => (
                blocks(&reply["content"], "text"),
                reply["stop_reason"].as_str().unwrap_or("unknown"),
            ),
            Self::OpenAi => {
                let answer = reply["output"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|item| item["type"] == "message")
                    .flat_map(|message| blocks(&message["content"], "output_text"))
                    .collect();
                (answer, reply["status"].as_str().unwrap_or("unknown"))
            }
        }
    }
}

fn anthropic_stream(body: &str) -> Result<Value, String> {
    let mut message = Value::Null;
    let mut text_blocks = BTreeMap::new();
    let mut stopped = false;
    for data in body.lines().filter_map(|line| line.strip_prefix("data: ")) {
        let event: Value = serde_json::from_str(data).map_err(|_| "invalid Anthropic event")?;
        match event["type"].as_str() {
            Some("message_start") => message = event["message"].clone(),
            Some("content_block_start") if event["content_block"]["type"] == "text" => {
                let index = event["index"].as_u64().ok_or("missing text block index")?;
                let text = event["content_block"]["text"]
                    .as_str()
                    .ok_or("invalid text block")?;
                if text_blocks.insert(index, text.to_owned()).is_some() {
                    return Err("duplicate text block".into());
                }
            }
            Some("content_block_delta") if event["delta"]["type"] == "text_delta" => {
                let index = event["index"].as_u64().ok_or("missing text block index")?;
                let block = text_blocks
                    .get_mut(&index)
                    .ok_or("text delta before block start")?;
                let delta = event["delta"]["text"]
                    .as_str()
                    .ok_or("invalid text delta")?;
                block.push_str(delta);
            }
            Some("message_delta") => {
                message["stop_reason"] = event["delta"]["stop_reason"].clone();
                if let Some(usage) = event["usage"].as_object() {
                    for (key, value) in usage {
                        message["usage"][key] = value.clone();
                    }
                }
            }
            Some("message_stop") => stopped = true,
            Some("error") => return Err("Anthropic returned a stream error".into()),
            _ => {}
        }
    }
    if !stopped || message["stop_reason"].as_str().is_none() {
        return Err("Anthropic stream ended before the final message".into());
    }
    message["content"] = Value::Array(
        text_blocks
            .into_values()
            .map(|text| json!({ "type": "text", "text": text }))
            .collect(),
    );
    Ok(message)
}

fn blocks<'a>(items: &'a Value, label: &str) -> Vec<&'a str> {
    items
        .as_array()
        .into_iter()
        .flatten()
        .filter(|item| item["type"] == label)
        .filter_map(|item| item["text"].as_str())
        .collect()
}

fn credential(file: &Path, name: &str) -> Result<String, String> {
    let data = fs::read_to_string(file).map_err(|_| "cannot read the selected .ENV file")?;
    let mut values = data.lines().filter_map(|line| {
        let line = line.trim_start_matches('\u{feff}').trim();
        let line = line.strip_prefix("export ").unwrap_or(line);
        let (field, value) = line.split_once('=')?;
        (field.trim() == name).then_some(value.trim())
    });
    let value = values.next().ok_or_else(|| format!("missing {name}"))?;
    let value = value
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .or_else(|| value.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
        .unwrap_or(value);
    if values.next().is_some() || value.is_empty() || !value.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(format!("{name} has an invalid or duplicate assignment"));
    }
    Ok(value.to_owned())
}

fn call(provider: &Provider, key: &str, endpoint: &str, request: &Value) -> Result<Value, String> {
    // Pass credentials through stdin. curl's command line and failure output stay redacted.
    let auth = match provider {
        Provider::Anthropic => format!("x-api-key: {key}"),
        Provider::OpenAi => format!("Authorization: Bearer {key}"),
    };
    let mut config = format!(
        "url = {}\nheader = {}\nheader = \"Content-Type: application/json\"\ndata-binary = {}\n",
        json!(endpoint),
        json!(auth),
        json!(request.to_string())
    );
    if matches!(provider, Provider::Anthropic) {
        config.push_str("header = \"anthropic-version: 2023-06-01\"\n");
    }
    let mut curl = Command::new("curl")
        .args([
            "--disable",
            "--silent",
            "--proto",
            "=https",
            "--connect-timeout",
            "20",
            "--max-time",
            "1200",
            "--write-out",
            "\n%{http_code}",
            "--config",
            "-",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| "cannot start curl")?;
    curl.stdin
        .take()
        .ok_or("curl input unavailable")?
        .write_all(config.as_bytes())
        .map_err(|_| "could not write the HTTPS request")?;
    let result = curl.wait_with_output().map_err(|_| "curl did not finish")?;
    if !result.status.success() {
        return Err(format!("HTTPS transport failed with {}", result.status));
    }
    let response = String::from_utf8(result.stdout).map_err(|_| "response encoding error")?;
    let (body, status) = response.rsplit_once('\n').ok_or("missing HTTP status")?;
    let status: u16 = status.parse().map_err(|_| "invalid HTTP status")?;
    if !(200..300).contains(&status) {
        let diagnostic: Value = serde_json::from_str(body).unwrap_or(Value::Null);
        let code = diagnostic["error"]["type"].as_str().unwrap_or("");
        let safe: String = code
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
            .take(80)
            .collect();
        return Err(format!("{} returned HTTP {status} {safe}", provider.name()));
    }
    match provider {
        Provider::Anthropic => anthropic_stream(body),
        Provider::OpenAi => {
            serde_json::from_str(body).map_err(|_| "provider returned invalid JSON".to_owned())
        }
    }
}

fn campaign_run(args: &[std::ffi::OsString]) -> Result<(), String> {
    let [command, others @ ..] = args else {
        return Err("missing campaign command".into());
    };
    match command.to_str() {
        Some("--init-campaign") => {
            let [ledger] = others else {
                return Err("usage: first_things_review --init-campaign <new-ledger-dir>".into());
            };
            campaign::Ledger::initialize(Path::new(ledger))
        }
        Some("--campaign-status") => {
            let [ledger] = others else {
                return Err("usage: first_things_review --campaign-status <ledger-dir>".into());
            };
            let status = campaign::Ledger::open(Path::new(ledger))?.status()?;
            println!(
                "{}",
                serde_json::to_string_pretty(&status).expect("serializable status")
            );
            Ok(())
        }
        Some("--campaign") => {
            let [ledger, env_file, model, scenario, output, budget @ ..] = others else {
                return Err("usage: first_things_review --campaign <ledger-dir> <.ENV> <model> <scenario.md> <new-output.json> [max-output-tokens effort]".into());
            };
            let model = campaign::Model::parse(model.to_str().ok_or("model ID must be UTF-8")?)?;
            let (limit, effort) = budget_args(budget)?;
            if limit > campaign::OUTPUT_CAP {
                return Err("output token limit exceeds campaign cap".into());
            }
            let ledger = campaign::Ledger::open(Path::new(ledger))?;
            let provider = match model {
                campaign::Model::Fable | campaign::Model::Opus => Provider::Anthropic,
                campaign::Model::Sol | campaign::Model::Astra => Provider::OpenAi,
            };
            let output = new_output(output)?;
            let scenario_path = Path::new(scenario);
            let bytes = fs::metadata(scenario_path)
                .map_err(|_| "cannot inspect scenario")?
                .len();
            if bytes > 32 * 1024 {
                return Err("scenario exceeds the campaign's 32 KiB input file cap".into());
            }
            let scenario = scenario_text(scenario_path)?;
            if scenario.len() > 32 * 1024 {
                return Err("scenario exceeds the campaign's 32 KiB input file cap".into());
            }
            let count_request = if matches!(provider, Provider::OpenAi) {
                Some(json!({ "model": model.id(), "input": scenario }))
            } else {
                None
            };
            let key = credential(Path::new(env_file), provider.key_name())?;
            let counted_input = count_request
                .as_ref()
                .map(|request| {
                    let reply = call(
                        &provider,
                        &key,
                        "https://api.openai.com/v1/responses/input_tokens",
                        request,
                    )?;
                    reply["input_tokens"]
                        .as_u64()
                        .ok_or_else(|| "OpenAI did not return a verified input count".to_owned())
                })
                .transpose()?;
            let bound = campaign::Bound::new(model, counted_input, limit)?;
            let mut request = provider.request(model.id(), &scenario, limit, effort);
            if matches!(provider, Provider::OpenAi) {
                request["service_tier"] = json!("default");
                request["truncation"] = json!("disabled");
                // An explicit cache mode with no breakpoints avoids paid writes.
                request["prompt_cache_options"] = json!({ "mode": "explicit" });
            }
            let request_sha256 = format!("{:x}", Sha256::digest(request.to_string()));
            let (reservation, reply) = ledger.reserve_and_run(bound, &request_sha256, |slot| {
                println!(
                    "campaign slot {:02} reserved {} nanodollars for {}",
                    slot.slot(),
                    slot.reserved_nanodollars(),
                    model.id()
                );
                call(&provider, &key, provider.endpoint(), &request)
            })?;
            if reply["model"].as_str() != Some(model.id()) {
                ledger.halt(&reservation, "unexpected response model")?;
                return Err("provider response model differs from the requested model".into());
            }
            match campaign::usage(&reservation, &reply) {
                campaign::Usage::Bounded(charge) => ledger.settle(&reservation, &reply, charge)?,
                campaign::Usage::Unknown => {
                    eprintln!("campaign usage incomplete; the full reservation remains");
                }
                campaign::Usage::Breach(reason) => {
                    ledger.halt(&reservation, reason)?;
                    return Err(reason.into());
                }
            }
            write_receipt(
                &provider,
                model.id(),
                &scenario,
                &request,
                &reply,
                limit,
                effort,
                &output,
            )?;
            require_completed_campaign_answer(&provider, &reply)
        }
        _ => Err("unknown campaign command".into()),
    }
}

fn require_completed_campaign_answer(provider: &Provider, reply: &Value) -> Result<(), String> {
    let (text, finish) = provider.text_and_finish(reply);
    let completed = match provider {
        Provider::Anthropic => finish == "end_turn",
        Provider::OpenAi => finish == "completed",
    };
    if completed && text.iter().any(|block| !block.trim().is_empty()) {
        Ok(())
    } else {
        Err("campaign returned no complete visible answer; see the saved receipt".into())
    }
}

fn budget_args(budget: &[std::ffi::OsString]) -> Result<(u64, &str), String> {
    let (limit, effort) = match budget {
        [] => (128000, "high"),
        [tokens, effort] => (
            tokens
                .to_str()
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|n| *n > 0)
                .ok_or("invalid output token limit")?,
            effort.to_str().ok_or("invalid reasoning effort")?,
        ),
        _ => return Err("provide an output token limit and effort together".into()),
    };
    if !matches!(effort, "low" | "medium" | "high" | "xhigh") {
        return Err("effort must be low, medium, high, or xhigh".into());
    }
    Ok((limit, effort))
}

fn new_output(output: &std::ffi::OsStr) -> Result<PathBuf, String> {
    let path = PathBuf::from(output);
    if path.exists() {
        return Err("choose a new output path to preserve the original receipt".into());
    }
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() && !parent.is_dir() {
            return Err("response receipt directory is absent".into());
        }
    }
    Ok(path)
}

fn scenario_text(path: &Path) -> Result<String, String> {
    let scenario = fs::read_to_string(path).map_err(|_| "cannot read scenario")?;
    if scenario.trim().is_empty() {
        return Err("empty scenario".into());
    }
    Ok(scenario)
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args
        .first()
        .and_then(|arg| arg.to_str())
        .is_some_and(|arg| arg.starts_with("--"))
    {
        return campaign_run(&args);
    }
    let [provider, env_file, model, scenario_file, output_file, budget @ ..] = args.as_slice()
    else {
        return Err("usage: first_things_review <anthropic|openai> <.ENV> <model> <scenario.md> <new-output.json> [max-output-tokens effort], or --campaign".into());
    };
    let (limit, effort) = budget_args(budget)?;
    let provider = match provider.to_str() {
        Some("anthropic") => Provider::Anthropic,
        Some("openai") => Provider::OpenAi,
        _ => return Err("unknown provider".into()),
    };
    let model = model.to_str().ok_or("model ID must be UTF-8")?;
    if model.is_empty()
        || !model
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
    {
        return Err("invalid model ID".into());
    }
    let output = new_output(output_file)?;
    let scenario = scenario_text(Path::new(scenario_file))?;
    let key = credential(Path::new(env_file), provider.key_name())?;
    let request = provider.request(model, &scenario, limit, effort);
    let reply = call(&provider, &key, provider.endpoint(), &request)?;
    write_receipt(
        &provider, model, &scenario, &request, &reply, limit, effort, &output,
    )
}

fn write_receipt(
    provider: &Provider,
    model: &str,
    scenario: &str,
    request: &Value,
    reply: &Value,
    limit: u64,
    effort: &str,
    output: &Path,
) -> Result<(), String> {
    let actual = reply["model"].as_str().ok_or("response has no model ID")?;
    if actual != model && !actual.starts_with(&format!("{model}-")) {
        return Err("provider returned a different model; review the configuration".into());
    }

    let (text, finish) = provider.text_and_finish(reply);
    let mut receipt = json!({
        "schema": "omega-codex.first-things-review/1",
        "provider": provider.name(),
        "requested_model": model,
        "response_model": actual,
        "request_sha256": format!("{:x}", Sha256::digest(request.to_string())),
        "scenario_sha256": format!("{:x}", Sha256::digest(scenario.as_bytes())),
        "response_id": reply["id"],
        "output_token_limit": limit,
        "reasoning_effort": effort,
        "finish": finish,
        "usage": reply["usage"],
        "answer": text.join("\n\n"),
    });
    if let Some(reason) = reply["incomplete_details"]["reason"].as_str() {
        receipt["incomplete_reason"] = json!(reason);
    }
    let mut destination = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(output)
        .map_err(|_| "cannot create response receipt")?;
    serde_json::to_writer_pretty(&mut destination, &receipt).map_err(|_| "cannot write receipt")?;
    writeln!(destination).map_err(|_| "cannot finish receipt")?;
    println!(
        "{} model {actual}: {finish}, {} text blocks",
        provider.name(),
        text.len()
    );
    Ok(())
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(problem) => {
            eprintln!("{problem}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn campaign_requires_completed_visible_answers() {
        let mut reply = json!({
            "status": "incomplete",
            "incomplete_details": { "reason": "max_output_tokens" },
            "output": [{ "type": "message", "content": [
                { "type": "output_text", "text": "partial answer" }
            ] }]
        });
        assert!(require_completed_campaign_answer(&Provider::OpenAi, &reply).is_err());
        reply["status"] = json!("completed");
        assert!(require_completed_campaign_answer(&Provider::OpenAi, &reply).is_ok());
        reply["output"][0]["content"][0]["text"] = json!(" ");
        assert!(require_completed_campaign_answer(&Provider::OpenAi, &reply).is_err());

        let mut reply = json!({
            "stop_reason": "max_tokens",
            "content": [{ "type": "text", "text": "partial answer" }]
        });
        assert!(require_completed_campaign_answer(&Provider::Anthropic, &reply).is_err());
        reply["stop_reason"] = json!("end_turn");
        assert!(require_completed_campaign_answer(&Provider::Anthropic, &reply).is_ok());
    }

    #[test]
    fn anthropic_stream_preserves_visible_blocks_and_thinking_only_stops() {
        let start = r#"data: {"type":"message_start","message":{"usage":{"input_tokens":7}}}"#;
        let limit = r#"data: {"type":"message_delta","delta":{"stop_reason":"max_tokens"},"usage":{"output_tokens":20}}"#;
        let done = r#"data: {"type":"message_stop"}"#;
        let raw = format!("{start}\n{limit}\n{done}");
        let parsed = anthropic_stream(&raw).unwrap();
        assert_eq!(
            Provider::Anthropic.text_and_finish(&parsed),
            (vec![], "max_tokens")
        );

        let visible = r#"data: {"type":"content_block_start","index":1,"content_block":{"type":"text","text":"A"}}
data: {"type":"content_block_delta","index":1,"delta":{"type":"text_delta","text":" B"}}
data: {"type":"content_block_start","index":3,"content_block":{"type":"text","text":"C"}}"#;
        let parsed = anthropic_stream(&format!("{start}\n{visible}\n{limit}\n{done}")).unwrap();
        assert_eq!(
            Provider::Anthropic.text_and_finish(&parsed),
            (vec!["A B", "C"], "max_tokens")
        );
        assert_eq!(
            parsed["usage"],
            json!({ "input_tokens": 7, "output_tokens": 20 })
        );
        assert!(anthropic_stream(&format!("{start}\n{visible}")).is_err());
    }
}
