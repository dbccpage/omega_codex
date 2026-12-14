//! Assemble the run receipt and hash it with `canon`.

use serde_json::{json, Map, Number, Value};

use crate::canon::canon_sha256;
use crate::validate::{exact, object, req_str};

const RECEIPT_KEYS: &[&str] = &[
    "status",
    "command",
    "git_rev",
    "input_sha256",
    "models",
    "calls",
    "cost_usd",
    "operads_found",
    "antibodies_kept",
    "antibodies_dropped",
    "authority_effect",
    "authorized_by",
];

pub fn receipt(body: &Value) -> Result<Value, String> {
    let map = object(body)?;
    exact(map, RECEIPT_KEYS)?;
    let status = req_str(map, "status")?;
    if !matches!(status, "refused" | "incomplete" | "sealed") {
        return Err("status must be refused, incomplete, or sealed".to_string());
    }
    let command = req_str(map, "command")?;
    if command.is_empty() {
        return Err("command must be a non-empty string".to_string());
    }
    let git_rev = req_str(map, "git_rev")?.to_string();
    let input_sha256 = req_str(map, "input_sha256")?;
    if !input_sha256.is_empty() && !is_sha256_hex(input_sha256) {
        return Err("input_sha256 must be empty or 64 lowercase hex characters".to_string());
    }
    let models = checked_models(map.get("models"))?;
    let calls = non_negative(map, "calls")?;
    let cost = integer_zero_cost(map.get("cost_usd"))?;
    let operads_found = non_negative(map, "operads_found")?;
    let antibodies_kept = non_negative(map, "antibodies_kept")?;
    let antibodies_dropped = non_negative(map, "antibodies_dropped")?;
    let authority = req_str(map, "authority_effect")?;
    if authority != "None" {
        return Err("authority_effect must be None".to_string());
    }
    if !matches!(map.get("authorized_by"), Some(Value::Null)) {
        return Err("authorized_by must be null".to_string());
    }
    let receipt = json!({
        "status": status,
        "command": command,
        "git_rev": git_rev,
        "input_sha256": input_sha256,
        "models": models,
        "calls": calls,
        "cost_usd": cost,
        "operads_found": operads_found,
        "antibodies_kept": antibodies_kept,
        "antibodies_dropped": antibodies_dropped,
        "authority_effect": "None",
        "authorized_by": Value::Null,
    });
    let (_canonical, digest) = canon_sha256(&receipt)?;
    Ok(json!({"ok": true, "receipt": receipt, "sha256": digest}))
}

fn checked_models(value: Option<&Value>) -> Result<Value, String> {
    let Some(Value::Object(map)) = value else {
        return Err("models must be an object".to_string());
    };
    exact(map, &["requested", "returned"])?;
    Ok(json!({
        "requested": string_array(map, "requested")?,
        "returned": string_array(map, "returned")?,
    }))
}

fn string_array(map: &Map<String, Value>, key: &str) -> Result<Vec<String>, String> {
    match map.get(key) {
        Some(Value::Array(items)) => items
            .iter()
            .enumerate()
            .map(|(index, item)| match item {
                Value::String(text) => Ok(text.clone()),
                _ => Err(format!("models.{key}[{index}] must be a string")),
            })
            .collect(),
        _ => Err(format!("models.{key} must be an array")),
    }
}

fn non_negative(map: &Map<String, Value>, key: &str) -> Result<i64, String> {
    match map.get(key) {
        Some(Value::Number(number)) => integer_non_negative(number, key),
        _ => Err(format!("property {key} must be an integer")),
    }
}

fn integer_non_negative(number: &Number, key: &str) -> Result<i64, String> {
    if number.is_f64() {
        return Err("float in hashed field".to_string());
    }
    match number.as_i64() {
        Some(value) if value >= 0 => Ok(value),
        Some(_) => Err(format!("property {key} must be >= 0")),
        None => Err(format!("property {key} must be an integer")),
    }
}

fn integer_zero_cost(value: Option<&Value>) -> Result<i64, String> {
    match value {
        Some(Value::Number(number)) => {
            let parsed = integer_non_negative(number, "cost_usd")?;
            if parsed != 0 {
                return Err("cost_usd must be integer 0".to_string());
            }
            Ok(0)
        }
        _ => Err("cost_usd must be integer 0".to_string()),
    }
}

fn is_sha256_hex(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
}
