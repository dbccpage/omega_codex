//! Seat-response checks. Types and the closed colour list are checked here.
//! A projection-only flag, a moment-only flag, a Welch slot, or a wider claim
//! string is stored. Those values are not rejected in this command.

use serde_json::{Map, Value};

pub const COLOURS: &[&str] = &[
    "Proof",
    "Code",
    "Audit",
    "Receipt",
    "Prompt",
    "Claim",
    "Counterexample",
];

const WELCH: &[&str] = &["unset", "k1", "k2", "other"];

pub fn validate(body: &Value) -> Result<Value, String> {
    let map = object(body)?;
    let seat = req_str(map, "seat")?;
    match seat {
        "Construct" => check_construct(map)?,
        "Discriminate" => check_discriminate(map)?,
        "Check" => check_check(map)?,
        "Critique" => check_critique(map)?,
        "Integrate" => check_integrate(map)?,
        _ => return Err(format!("unknown seat: {seat}")),
    }
    Ok(serde_json::json!({"ok": true, "valid": true}))
}

fn check_construct(map: &Map<String, Value>) -> Result<(), String> {
    exact(
        map,
        &[
            "seat",
            "colour",
            "trace_id",
            "candidate_text",
            "route_or_gap",
            "breaks_d4",
            "breaks_d5",
            "projection_only",
            "moment_only",
            "welch_k",
            "claim_bound",
        ],
    )?;
    shared(map, None)?;
    req_str(map, "candidate_text")?;
    req_str(map, "route_or_gap")?;
    req_str(map, "breaks_d4")?;
    req_str(map, "breaks_d5")?;
    req_bool(map, "projection_only")?;
    req_bool(map, "moment_only")?;
    req_enum(map, "welch_k", WELCH)?;
    req_str(map, "claim_bound")?;
    Ok(())
}

fn check_discriminate(map: &Map<String, Value>) -> Result<(), String> {
    exact(
        map,
        &[
            "seat",
            "colour",
            "trace_id",
            "counterexample_or_observation",
            "conflated_pair",
            "breaks_d4",
            "breaks_d5",
            "projection_only",
            "moment_only",
            "welch_k",
        ],
    )?;
    shared(map, None)?;
    req_str(map, "counterexample_or_observation")?;
    req_str(map, "conflated_pair")?;
    req_str(map, "breaks_d4")?;
    req_str(map, "breaks_d5")?;
    req_bool(map, "projection_only")?;
    req_bool(map, "moment_only")?;
    req_enum(map, "welch_k", WELCH)?;
    Ok(())
}

fn check_check(map: &Map<String, Value>) -> Result<(), String> {
    exact(
        map,
        &[
            "seat",
            "colour",
            "trace_id",
            "passed",
            "loss",
            "residuals",
            "target_trace_ids",
        ],
    )?;
    shared(map, Some("Audit"))?;
    req_bool(map, "passed")?;
    req_str(map, "loss")?;
    req_str_array(map, "residuals")?;
    req_str_array(map, "target_trace_ids")?;
    Ok(())
}

fn check_critique(map: &Map<String, Value>) -> Result<(), String> {
    exact(
        map,
        &["seat", "colour", "trace_id", "bound_trace_id", "objections"],
    )?;
    shared(map, None)?;
    req_str(map, "bound_trace_id")?;
    let objections = req_array(map, "objections")?;
    for (index, item) in objections.iter().enumerate() {
        let obj = object(item).map_err(|_| format!("objections[{index}] must be an object"))?;
        exact(obj, &["text", "asks_check"]).map_err(|err| format!("objections[{index}]: {err}"))?;
        req_str(obj, "text")?;
        req_bool(obj, "asks_check")?;
    }
    Ok(())
}

fn check_integrate(map: &Map<String, Value>) -> Result<(), String> {
    exact(
        map,
        &[
            "seat",
            "colour",
            "trace_id",
            "decision",
            "revised_text",
            "reused_witness_digest",
            "byte_change_is_new_candidate",
        ],
    )?;
    shared(map, None)?;
    req_enum(map, "decision", &["stop", "continue"])?;
    req_str(map, "revised_text")?;
    req_str(map, "reused_witness_digest")?;
    req_bool(map, "byte_change_is_new_candidate")?;
    Ok(())
}

fn shared(map: &Map<String, Value>, colour_must: Option<&str>) -> Result<(), String> {
    refuse_floats(map)?;
    let colour = req_str(map, "colour")?;
    if !COLOURS.contains(&colour) {
        return Err(format!("undeclared colour: {colour}"));
    }
    if let Some(required) = colour_must {
        if colour != required {
            return Err(format!("colour must be {required}"));
        }
    }
    let trace_id = req_str(map, "trace_id")?;
    if trace_id.is_empty() {
        return Err("trace_id must be a non-empty string".to_string());
    }
    Ok(())
}

fn refuse_floats(map: &Map<String, Value>) -> Result<(), String> {
    for value in map.values() {
        refuse_floats_value(value)?;
    }
    Ok(())
}

fn refuse_floats_value(value: &Value) -> Result<(), String> {
    match value {
        Value::Number(number) if number.is_f64() || (number.as_i64().is_none() && number.as_u64().is_none()) => {
            Err("float in hashed field".to_string())
        }
        Value::Array(items) => {
            for item in items {
                refuse_floats_value(item)?;
            }
            Ok(())
        }
        Value::Object(map) => refuse_floats(map),
        _ => Ok(()),
    }
}

pub fn object(value: &Value) -> Result<&Map<String, Value>, String> {
    value.as_object().ok_or_else(|| "expected an object".to_string())
}

pub fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(format!("missing property: {key}"));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(format!("extra property: {key}"));
        }
    }
    Ok(())
}

pub fn req_str<'a>(map: &'a Map<String, Value>, key: &str) -> Result<&'a str, String> {
    match map.get(key) {
        Some(Value::String(text)) => Ok(text),
        Some(_) => Err(format!("property {key} must be a string")),
        None => Err(format!("missing property: {key}")),
    }
}

pub fn req_bool(map: &Map<String, Value>, key: &str) -> Result<bool, String> {
    match map.get(key) {
        Some(Value::Bool(value)) => Ok(*value),
        Some(_) => Err(format!("property {key} must be a boolean")),
        None => Err(format!("missing property: {key}")),
    }
}

fn req_enum<'a>(map: &'a Map<String, Value>, key: &str, allowed: &[&str]) -> Result<&'a str, String> {
    let text = req_str(map, key)?;
    if allowed.contains(&text) {
        Ok(text)
    } else {
        Err(format!("property {key} must be one of {}", allowed.join(", ")))
    }
}

fn req_array<'a>(map: &'a Map<String, Value>, key: &str) -> Result<&'a Vec<Value>, String> {
    match map.get(key) {
        Some(Value::Array(items)) => Ok(items),
        Some(_) => Err(format!("property {key} must be an array")),
        None => Err(format!("missing property: {key}")),
    }
}

fn req_str_array(map: &Map<String, Value>, key: &str) -> Result<(), String> {
    let items = req_array(map, key)?;
    for (index, item) in items.iter().enumerate() {
        if !item.is_string() {
            return Err(format!("property {key}[{index}] must be a string"));
        }
    }
    Ok(())
}
