//! Woland v003 closed eight-letter tape.
//! v001 validate, canon, mine, screen, and receipt stay in `woland_v001`.
//! v002 budget states stay in `woland_v002`.

#![forbid(unsafe_code)]

use serde_json::Value;

pub mod tape;

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    match cmd {
        "tape" => tape::tape(body),
        _ => Err(format!("unknown command: {cmd}")),
    }
}
