//! Ports and pure parsing for BQNF fixture cases, and the filesystem loader.
//!
//! Ports domain/fixture_ports.py and bqnf_fixture_loader.py. The loader reads
//! JSON. PyYAML is not available, so a `.yaml`/`.yml` fixture is accepted
//! only when its text is JSON (which YAML reads the same); other YAML is a
//! BQNF_FIXTURE_PARSE_REFUSED refusal.

use super::pyval::str_repr;
use super::rop::{Refusal, RopResult};
use serde_json::{Map, Value};
use std::path::Path;

/// One fixture case.
pub type BqnfFixture = Map<String, Value>;
/// The cases of one fixture document.
pub type BqnfFixtures = Vec<BqnfFixture>;

/// Injected boundary for reading fixture documents.
pub trait BqnfFixtureLoaderPort {
    fn load(&self, location: &str) -> RopResult<BqnfFixtures>;
}

/// Normalize decoded JSON data without performing I/O: a case, a list of
/// cases, or a mapping with a `fixtures` entry.
pub fn parse_bqnf_fixture_payload(payload: &Value) -> RopResult<BqnfFixtures> {
    let cases = match payload {
        Value::Object(m) if m.contains_key("fixtures") => &m["fixtures"],
        other => other,
    };
    let list: Vec<&Value> = match cases {
        Value::Object(_) => vec![cases],
        Value::Array(a) => a.iter().collect(),
        _ => {
            return Err(Refusal::internal(
                "BQNF_FIXTURE_SHAPE_REFUSED",
                "Fixture payload must be a case, a list of cases, or a fixtures mapping",
                "bqnf.fixture.parse",
            ))
        }
    };
    list.into_iter()
        .map(|case| match case {
            Value::Object(m) => Ok(m.clone()),
            _ => Err(Refusal::internal(
                "BQNF_FIXTURE_CASE_REFUSED",
                "Every BQNF fixture case must be a mapping",
                "bqnf.fixture.parse",
            )),
        })
        .collect()
}

/// Load a fixture document from an explicitly supplied filesystem location.
#[derive(Clone, Copy, Debug, Default)]
pub struct JsonYamlBqnfFixtureLoader;

fn os_error_text(e: &std::io::Error, location: &str) -> String {
    match e.raw_os_error() {
        Some(code) => {
            let full = e.to_string();
            let text = full.split(" (os error").next().unwrap_or(&full);
            format!("[Errno {code}] {text}: {}", str_repr(location))
        }
        None => e.to_string(),
    }
}

/// Python's message for the first invalid UTF-8 sequence.
fn utf8_error_text(bytes: &[u8], e: &std::str::Utf8Error) -> String {
    let pos = e.valid_up_to();
    let b = bytes[pos];
    match e.error_len() {
        None => {
            let end = bytes.len() - 1;
            if end > pos {
                format!("'utf-8' codec can't decode bytes in position {pos}-{end}: unexpected end of data")
            } else {
                format!("'utf-8' codec can't decode byte 0x{b:02x} in position {pos}: unexpected end of data")
            }
        }
        Some(_) => {
            let reason = if (0x80..0xc2).contains(&b) || b >= 0xf5 { "invalid start byte" } else { "invalid continuation byte" };
            format!("'utf-8' codec can't decode byte 0x{b:02x} in position {pos}: {reason}")
        }
    }
}

impl BqnfFixtureLoaderPort for JsonYamlBqnfFixtureLoader {
    fn load(&self, location: &str) -> RopResult<BqnfFixtures> {
        let read_refusal = |msg: String| {
            Refusal::internal("BQNF_FIXTURE_READ_REFUSED", &format!("Unable to read BQNF fixture: {msg}"), "bqnf.fixture.load")
        };
        let bytes = std::fs::read(location).map_err(|e| read_refusal(os_error_text(&e, location)))?;
        let text = std::str::from_utf8(&bytes).map_err(|e| read_refusal(utf8_error_text(&bytes, &e)))?;
        let yaml = Path::new(location)
            .extension()
            .and_then(|x| x.to_str())
            .is_some_and(|x| matches!(x.to_lowercase().as_str(), "yaml" | "yml"));
        let payload: Value = serde_json::from_str(text).map_err(|e| {
            let detail = if yaml { format!("YAML fixtures are read only when they are JSON text ({e})") } else { e.to_string() };
            Refusal::internal(
                "BQNF_FIXTURE_PARSE_REFUSED",
                &format!("Unable to parse BQNF fixture: {detail}"),
                "bqnf.fixture.load",
            )
        })?;
        parse_bqnf_fixture_payload(&payload)
    }
}
