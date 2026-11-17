//! Shared helpers for the `ir_*` test files (included with `#[path]`).
#![allow(dead_code)]

use normal_forms::cochain::pyval::py_repr;
use normal_forms::ir::{ConstructiveWitnessPair, KernelEvaluationReceipt, Row};
use serde_json::Value;

/// Build a row from a JSON object literal.
pub fn row(v: Value) -> Row {
    match v {
        Value::Object(m) => m,
        other => panic!("row literal must be an object, got {other}"),
    }
}

pub fn rows(v: Value) -> Vec<Row> {
    match v {
        Value::Array(items) => items.into_iter().map(row).collect(),
        other => panic!("rows literal must be an array, got {other}"),
    }
}

pub fn py_bool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

/// The witness rendering used by the Python dump scripts.
pub fn cx_line(c: Option<&ConstructiveWitnessPair>) -> String {
    match c {
        None => "-".to_string(),
        Some(c) => format!(
            "{},{},{},{},{},{},{}",
            c.left_id,
            c.right_id,
            c.witness_kind,
            c.feature,
            py_repr(&c.left_value),
            py_repr(&c.right_value),
            c.collapsed_image.py_repr()
        ),
    }
}

/// One receipt line, in the format the Python dump scripts print:
/// `tag|admitted|local|canonical|d/a/o|witness|ledger digest|reason`.
pub fn receipt_line(tag: &str, r: &KernelEvaluationReceipt) -> String {
    let led = r
        .loss_ledger
        .as_ref()
        .and_then(|l| l.get("merkle_digest"))
        .and_then(Value::as_str)
        .unwrap_or("-")
        .to_string();
    format!(
        "{tag}|{}|{}|{}|{}/{}/{}|{}|{led}|{}",
        py_bool(r.admitted),
        r.local_terminal,
        r.canonical_terminal,
        r.distinction_witnesses.len(),
        r.admissible_collisions.len(),
        r.obstructed_collisions.len(),
        cx_line(r.minimal_counterexample.as_ref()),
        r.reason
    )
}

/// Every receipt keeps certification apart from authorization.
pub fn assert_firewall(r: &KernelEvaluationReceipt) {
    assert!(!r.authorized);
    assert_eq!(r.authority_effect, "None");
    assert!(!r.certified_implies_authorized);
}
