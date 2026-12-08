//! Host interface for the teamwork gluing checkpoint. AuthorityEffect: None.
use omega_woland::teamwork::gluing_checkpoint::{
    teamwork_gluing_checkpoint, TeamworkConstantClaim, TeamworkGluingError,
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{self, Read};
use std::path::PathBuf;
use std::process::ExitCode;

const SCHEMA: &str = "omega.woland.teamwork-gluing.v1";
const MAX_INPUT: u64 = 65_536;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    claims: Vec<TeamworkConstantClaim>,
}

fn refusal(code: &str) -> (u8, Value) {
    (
        2,
        json!({"schema_version": SCHEMA, "status": "REFUSED", "code": code, "authority_effect": "None"}),
    )
}

fn run() -> (u8, Value) {
    let mut args = std::env::args_os().skip(1);
    let mut wal = None;
    let mut declared = Vec::new();
    while let Some(arg) = args.next() {
        if arg == "--wal" {
            let Some(path) = args.next() else {
                return refusal("GLUING_CHECK_USAGE");
            };
            if wal.is_some() || path.is_empty() || path.to_string_lossy().starts_with("--") {
                return refusal("GLUING_CHECK_USAGE");
            }
            wal = Some(PathBuf::from(path));
        } else if arg == "--declare" {
            let Some(value) = args.next().and_then(|value| value.into_string().ok()) else {
                return refusal("GLUING_CHECK_USAGE");
            };
            if value.trim().is_empty() || value.starts_with("--") {
                return refusal("GLUING_CHECK_USAGE");
            }
            declared.push(value);
        } else {
            return refusal("GLUING_CHECK_USAGE");
        }
    }
    let Some(wal) = wal else {
        return refusal("GLUING_CHECK_USAGE");
    };
    if declared.is_empty() {
        return refusal("GLUING_CHECK_USAGE");
    }
    let mut bytes = Vec::new();
    if io::stdin()
        .lock()
        .take(MAX_INPUT + 1)
        .read_to_end(&mut bytes)
        .is_err()
        || bytes.len() as u64 > MAX_INPUT
    {
        return refusal("GLUING_CHECK_INPUT_INVALID");
    }
    let Ok(input) = serde_json::from_slice::<Input>(&bytes) else {
        return refusal("GLUING_CHECK_INPUT_INVALID");
    };
    let names: Vec<&str> = declared.iter().map(String::as_str).collect();
    match teamwork_gluing_checkpoint(&wal, &names, &input.claims) {
        Ok(glued) => (
            0,
            json!({"schema_version": SCHEMA, "status":"COMPATIBLE", "glued_constants":glued, "conflicts":[], "authority_effect":"None"}),
        ),
        Err(TeamworkGluingError::Obstruction(conflicts)) => (
            1,
            json!({"schema_version": SCHEMA, "status":"OBSTRUCTION", "code":"TEAMWORK_GLUING_OBSTRUCTION", "glued_constants":{}, "conflicts":conflicts, "authority_effect":"None"}),
        ),
        Err(TeamworkGluingError::Refused(error)) => refusal(&error.code),
    }
}

fn main() -> ExitCode {
    let (code, receipt) = run();
    println!("{receipt}");
    ExitCode::from(code)
}
