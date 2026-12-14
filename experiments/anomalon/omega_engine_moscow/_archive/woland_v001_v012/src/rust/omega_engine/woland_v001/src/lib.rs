//! Woland v001 deterministic core.
//! `canon_sha256` is the only hasher for JSON records.

#![forbid(unsafe_code)]

use serde_json::{json, Value};

pub mod canon;
pub mod mine;
mod pattern;
pub mod receipt;
pub mod screen;
pub mod validate;

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    match cmd {
        "validate" => validate::validate(body),
        "canon" => {
            let (canonical, digest) = canon::canon_sha256(body)?;
            Ok(json!({"ok": true, "canonical": canonical, "sha256": digest}))
        }
        "mine-operads" => mine::mine_operads(body),
        "screen" => screen::screen(body),
        "receipt" => receipt::receipt(body),
        _ => Err(format!("unknown command: {cmd}")),
    }
}
