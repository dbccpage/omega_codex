//! Canonical JSON hashing, Windows-safe shard path helpers, and UTC timestamps.

use crate::dag_v2::model::{EdgeTermsDoc, GateCheck, GateError, GateReceipt, GateStatus, TargetKind, VerifyMode};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};

pub const MAX_STEM_CHARS: usize = 80;

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    hex::encode(digest)
}

pub fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn is_hex40(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Recursively canonicalize any JSON Value so all object keys are sorted via BTreeMap.
pub fn canonicalize_value(val: &Value) -> Value {
    match val {
        Value::Object(map) => {
            let mut sorted: BTreeMap<String, Value> = BTreeMap::new();
            for (k, v) in map {
                sorted.insert(k.clone(), canonicalize_value(v));
            }
            let out: serde_json::Map<String, Value> = sorted.into_iter().collect();
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(arr.iter().map(canonicalize_value).collect()),
        other => other.clone(),
    }
}

pub fn canonical_json_string<T: Serialize>(value: &T) -> Result<String, GateError> {
    let raw = serde_json::to_value(value).map_err(|e| GateError::JsonSerialize(e.to_string()))?;
    let canonical = canonicalize_value(&raw);
    serde_json::to_string(&canonical).map_err(|e| GateError::JsonSerialize(e.to_string()))
}

#[derive(Serialize)]
struct DocShaPayload<'a> {
    doc_id: &'a str,
    title: &'a str,
    rule_ids: &'a [String],
    terms_applied: &'a [String],
    rationale: &'a str,
    countermodels_and_excluded_scope: &'a [String],
    witness_locators: &'a [crate::dag_v2::model::ArtifactLocator],
}

/// Compute canonical `doc_sha256` matching Python `migrate_v1_to_v2.compute_doc_sha256`.
pub fn compute_doc_sha256(doc: &EdgeTermsDoc) -> Result<String, GateError> {
    let payload = DocShaPayload {
        doc_id: &doc.doc_id,
        title: &doc.title,
        rule_ids: &doc.rule_ids,
        terms_applied: &doc.terms_applied,
        rationale: &doc.rationale,
        countermodels_and_excluded_scope: &doc.countermodels_and_excluded_scope,
        witness_locators: &doc.witness_locators,
    };
    let s = canonical_json_string(&payload)?;
    Ok(sha256_hex(s.as_bytes()))
}

#[derive(Serialize)]
struct ReceiptShaPayload<'a> {
    schema_version: &'a str,
    target_id: &'a str,
    target_kind: TargetKind,
    mode: VerifyMode,
    status: GateStatus,
    checks: &'a [GateCheck],
    summary: &'a BTreeMap<String, usize>,
}

/// Deterministic `receipt_sha256` over the evaluated checks and summary (independent of wall clock).
pub fn compute_receipt_sha256(receipt: &GateReceipt) -> Result<String, GateError> {
    let payload = ReceiptShaPayload {
        schema_version: &receipt.schema_version,
        target_id: &receipt.target_id,
        target_kind: receipt.target_kind,
        mode: receipt.mode,
        status: receipt.status,
        checks: &receipt.checks,
        summary: &receipt.summary,
    };
    let s = canonical_json_string(&payload)?;
    Ok(sha256_hex(s.as_bytes()))
}

pub fn shard_prefix(identifier: &str) -> String {
    let h = sha256_hex(identifier.as_bytes());
    h.chars().take(2).collect()
}

pub fn fs_stem(identifier: &str) -> String {
    let replaced = identifier.to_ascii_lowercase().replace("::", "__").replace(':', "__");
    let mut cleaned = String::with_capacity(replaced.len());
    let mut prev_us = false;
    for c in replaced.chars() {
        let valid = c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_';
        if valid {
            cleaned.push(c);
            prev_us = false;
        } else if !prev_us {
            cleaned.push('_');
            prev_us = true;
        }
    }
    let trimmed = cleaned.trim_matches('_').to_string();
    let base = if trimmed.is_empty() { "id".to_string() } else { trimmed };
    if base.len() > MAX_STEM_CHARS {
        let digest: String = sha256_hex(identifier.as_bytes()).chars().take(12).collect();
        let head = base.chars().take(64).collect::<String>().trim_end_matches('_').to_string();
        format!("{head}_{digest}")
    } else {
        base
    }
}

pub fn utc_now_iso() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let (days, rem) = (secs.div_euclid(86_400), secs.rem_euclid(86_400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3_600,
        (rem % 3_600) / 60,
        rem % 60
    )
}
