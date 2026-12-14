//! Canonical JSON and the only SHA-256 used for hashed records.
//!
//! Object keys sort by their UTF-8 bytes. For the ASCII keys this crate
//! hashes, that order matches JCS. A JSON number that is not an integer,
//! including `0.0`, is refused.

use serde_json::{Map, Number, Value};
use sha2::{Digest, Sha256};

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

pub fn canonicalize(value: &Value) -> Result<String, String> {
    let mut out = String::new();
    write_canon(&mut out, value)?;
    Ok(out)
}

pub fn canon_sha256(value: &Value) -> Result<(String, String), String> {
    let canonical = canonicalize(value)?;
    let digest = sha256_hex(canonical.as_bytes());
    Ok((canonical, digest))
}

fn write_canon(out: &mut String, value: &Value) -> Result<(), String> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Number(number) => write_integer(out, number)?,
        Value::String(text) => {
            out.push_str(&serde_json::to_string(text).map_err(|err| err.to_string())?);
        }
        Value::Array(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                write_canon(out, item)?;
            }
            out.push(']');
        }
        Value::Object(map) => write_object(out, map)?,
    }
    Ok(())
}

fn write_integer(out: &mut String, number: &Number) -> Result<(), String> {
    if number.is_f64() {
        return Err("float in hashed field".to_string());
    }
    if let Some(value) = number.as_i64() {
        out.push_str(&value.to_string());
        return Ok(());
    }
    if let Some(value) = number.as_u64() {
        out.push_str(&value.to_string());
        return Ok(());
    }
    Err("float in hashed field".to_string())
}

fn write_object(out: &mut String, map: &Map<String, Value>) -> Result<(), String> {
    let mut keys: Vec<&String> = map.keys().collect();
    keys.sort();
    out.push('{');
    for (index, key) in keys.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str(&serde_json::to_string(key).map_err(|err| err.to_string())?);
        out.push(':');
        write_canon(out, &map[*key])?;
    }
    out.push('}');
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn sorts_keys_and_rejects_float_zero() {
        let value = json!({"b": 1, "a": {"d": true, "c": "x"}});
        let text = canonicalize(&value).unwrap();
        assert_eq!(text, r#"{"a":{"c":"x","d":true},"b":1}"#);
        let float_zero = json!({"cost_usd": 0.0});
        assert_eq!(
            canonicalize(&float_zero).unwrap_err(),
            "float in hashed field"
        );
    }
}
