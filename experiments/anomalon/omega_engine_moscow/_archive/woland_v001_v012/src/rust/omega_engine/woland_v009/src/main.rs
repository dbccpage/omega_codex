//! One JSON command on stdin, one JSON object on stdout.

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut stdin = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut stdin) {
        return fail(&format!("stdin read failed: {err}"));
    }
    let envelope: serde_json::Value = match serde_json::from_str(&stdin) {
        Ok(value) => value,
        Err(err) => return fail(&format!("stdin is not JSON: {err}")),
    };
    let Some(map) = envelope.as_object() else {
        return fail("stdin must be an object");
    };
    if map.len() != 2 || !map.contains_key("cmd") || !map.contains_key("body") {
        return fail("stdin object must contain cmd and body");
    }
    let Some(cmd) = map.get("cmd").and_then(|value| value.as_str()) else {
        return fail("cmd must be a string");
    };
    match woland_v009::dispatch(cmd, &map["body"]) {
        Ok(value) => write_json(&value),
        Err(err) => fail(&err),
    }
}

fn write_json(value: &serde_json::Value) -> ExitCode {
    match serde_json::to_string(value) {
        Ok(text) => {
            println!("{text}");
            ExitCode::SUCCESS
        }
        Err(err) => fail(&format!("stdout encode failed: {err}")),
    }
}

fn fail(message: &str) -> ExitCode {
    let payload =
        serde_json::json!({"ok": false, "error": message, "row": null, "authorized_by": null});
    if let Ok(text) = serde_json::to_string(&payload) {
        let _ = writeln!(io::stdout(), "{text}");
    }
    ExitCode::from(1)
}
