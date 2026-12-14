//! Woland v002 budget record.
//! v001 validate, canon, mine, screen, and receipt stay in `woland_v001`.

#![forbid(unsafe_code)]

use serde_json::Value;

pub mod budget;

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    match cmd {
        "budget" => budget::budget(body),
        _ => Err(format!("unknown command: {cmd}")),
    }
}
