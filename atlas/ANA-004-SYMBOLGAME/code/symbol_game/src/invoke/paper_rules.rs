//! Runtime wire for the research-paper rules. AuthorityEffect: None.
//!
//! The rules, text probes and review adjudication live in
//! `symbol_game_runtime::paper_rules`; this module only routes actions.
//! A `_file` action reads its request from a digest-bound file, the shape
//! `RustSymbolGameHost.invoke_runtime_with_file` writes for large packages.

use super::{outcome_err, outcome_ok, RuntimeOutcomeV1, RuntimeRequestV1};
use symbol_game_runtime::paper_rules::{self, pandoc, review};
use serde_json::Value;
use std::io::Read;

const MAX_BOUND_FILE_BYTES: u64 = 64 * 1024 * 1024;

fn bound_file(payload: &Value) -> Result<Value, String> {
    use sha2::{Digest, Sha256};
    let invalid = |message: &str| format!("HOST_BOUND_FILE_INVALID: {message}");
    let size = payload["size"]
        .as_u64()
        .filter(|size| *size <= MAX_BOUND_FILE_BYTES)
        .ok_or_else(|| invalid("bound artifact size must be at most 64 MiB"))?;
    let path = payload["request_file"]
        .as_str()
        .ok_or_else(|| invalid("bound artifact path required"))?;
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .map_err(|e| invalid(&e.to_string()))?
        .take(size + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| invalid(&e.to_string()))?;
    let digest = format!("sha256:{}", hex::encode(Sha256::digest(&bytes)));
    if bytes.len() as u64 != size || digest != payload["sha256"].as_str().unwrap_or("") {
        return Err(invalid(
            "bound artifact size or digest does not match its bytes",
        ));
    }
    serde_json::from_slice(&bytes).map_err(|e| invalid(&e.to_string()))
}

fn run(kernel: &str, payload: &Value) -> Result<Value, String> {
    match kernel {
        "paper_rules_catalog" => Ok(paper_rules::catalog()),
        "paper_rules_evaluate" => paper_rules::evaluate(payload),
        "paper_text_probe" => pandoc::probe(payload),
        "paper_review_adjudicate" => review::adjudicate(payload),
        other => Err(format!("unsupported runtime action: {other}")),
    }
}

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if !req.payload.is_object() {
        return outcome_err(action, "payload must be a JSON object");
    }
    let result = match action.strip_suffix("_file") {
        Some(kernel) => bound_file(&req.payload).and_then(|request| run(kernel, &request)),
        None => run(action, &req.payload),
    };
    match result {
        Ok(value) => outcome_ok(action, value),
        Err(error) => outcome_err(action, error),
    }
}
