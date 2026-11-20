//! Wire helpers for the PR-audit decisions. AuthorityEffect: None.
//!
//! `python_json_bytes` writes the bytes Python's
//! `json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False)`
//! writes for the null, bool, integer, string, list and dict values these
//! contracts use, so digests match the retired Python ones.

use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::io::Write;

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

pub(crate) fn is_lower_hex(value: &str, len: usize) -> bool {
    value.len() == len
        && value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Object with exactly the named keys, or the given refusal code.
pub(crate) fn exact_object<'a>(
    value: &'a Value,
    keys: &[&str],
    code: &'static str,
) -> Result<&'a Map<String, Value>, super::PrAuditRefusal> {
    let Value::Object(map) = value else {
        return Err(super::PrAuditRefusal::code(code));
    };
    let wanted: BTreeSet<&str> = keys.iter().copied().collect();
    let actual: BTreeSet<&str> = map.keys().map(String::as_str).collect();
    if wanted != actual {
        return Err(super::PrAuditRefusal::code(code));
    }
    Ok(map)
}

pub(crate) fn python_json_bytes(value: &Value) -> Result<Vec<u8>, &'static str> {
    let mut out = Vec::new();
    write_value(value, &mut out)?;
    Ok(out)
}

fn write_value(value: &Value, out: &mut Vec<u8>) -> Result<(), &'static str> {
    match value {
        Value::Null => out.extend_from_slice(b"null"),
        Value::Bool(true) => out.extend_from_slice(b"true"),
        Value::Bool(false) => out.extend_from_slice(b"false"),
        Value::Number(number) => {
            if let Some(v) = number.as_i64() {
                out.extend_from_slice(v.to_string().as_bytes());
            } else if let Some(v) = number.as_u64() {
                out.extend_from_slice(v.to_string().as_bytes());
            } else {
                return Err("non-integer number refused");
            }
        }
        Value::String(text) => write_string(text, out),
        Value::Array(items) => {
            out.push(b'[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(b',');
                }
                write_value(item, out)?;
            }
            out.push(b']');
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push(b'{');
            for (index, key) in keys.iter().enumerate() {
                if index > 0 {
                    out.push(b',');
                }
                write_string(key, out);
                out.push(b':');
                write_value(&map[*key], out)?;
            }
            out.push(b'}');
        }
    }
    Ok(())
}

fn write_string(text: &str, out: &mut Vec<u8>) {
    out.push(b'"');
    for ch in text.chars() {
        match ch {
            '"' => out.extend_from_slice(br#"\""#),
            '\\' => out.extend_from_slice(br"\\"),
            '\n' => out.extend_from_slice(br"\n"),
            '\r' => out.extend_from_slice(br"\r"),
            '\t' => out.extend_from_slice(br"\t"),
            '\u{0008}' => out.extend_from_slice(br"\b"),
            '\u{000c}' => out.extend_from_slice(br"\f"),
            ch if (ch as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", ch as u32);
            }
            ch => {
                let mut buf = [0u8; 4];
                out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
            }
        }
    }
    out.push(b'"');
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn python_profile_keeps_non_ascii_raw_and_escapes_controls() {
        let bytes =
            python_json_bytes(&json!({"b": "é\u{2028}\u{1}\"\n", "a": [1, null, true]})).unwrap();
        assert_eq!(
            String::from_utf8(bytes).unwrap(),
            "{\"a\":[1,null,true],\"b\":\"é\u{2028}\\u0001\\\"\\n\"}"
        );
    }

    #[test]
    fn exact_object_refuses_missing_and_extra_keys() {
        assert!(exact_object(&json!({"a": 1}), &["a"], "X").is_ok());
        assert_eq!(
            exact_object(&json!({"a": 1, "b": 2}), &["a"], "X")
                .unwrap_err()
                .code,
            "X"
        );
        assert_eq!(exact_object(&json!({}), &["a"], "X").unwrap_err().code, "X");
        assert_eq!(exact_object(&json!([]), &["a"], "X").unwrap_err().code, "X");
    }
}
