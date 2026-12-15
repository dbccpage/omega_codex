//! Parity of the normal-form and finite DPO checks with their frozen Python capture.
//!
//! AuthorityEffect: None.
//!
//! `fixtures/python_normal_forms_v1.json` holds requests in the runtime wire form and
//! the answers of the retired Python modules (`normal_forms/relational.py`,
//! `relational_advanced.py`, `topology.py`, `quantum_forms.py`, `bqnf_validator.py`,
//! `rewriting/finite_dpo.py`; readable at the commit named in `source_commit`).
//! Python rendered sets in hash order; the capture sorts set literals in messages,
//! which is the order the Rust side renders. Python BQNF amounts were floats; the
//! capture writes them as exact fractions, and every captured amount is dyadic.

use omega_solvers::cert_normal_forms::wire;
use serde_json::{json, Value};

const FIXTURE: &str = include_str!("fixtures/python_normal_forms_v1.json");

fn answer_ok(answer: Value) -> Value {
    answer.get("ok").cloned().unwrap_or(answer)
}

#[test]
fn every_captured_case_matches() {
    let fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    assert_eq!(
        fixture["freeze"],
        "python-pfp-normal-forms-and-finite-dpo-v1"
    );
    let cases = fixture["cases"].as_array().unwrap();
    assert!(cases.len() > 200);
    let mut mismatches = Vec::new();
    for (index, case) in cases.iter().enumerate() {
        let (request, expected) = (&case["request"], &case["expected"]);
        let (got, want) = match case["kind"].as_str().unwrap() {
            "relational" => (
                answer_ok(wire::evaluate_relational(request)),
                expected.clone(),
            ),
            "relational_raw" => (wire::evaluate_relational(request), expected.clone()),
            "tsnf" => (answer_ok(wire::evaluate_tsnf(request)), expected.clone()),
            "micnf" => (wire::evaluate_micnf(request), expected.clone()),
            "bqnf" => (answer_ok(wire::evaluate_bqnf(request)), expected.clone()),
            "dpo" => {
                let answer = wire::evaluate_finite_dpo(request);
                if let Some(code) = expected.pointer("/error/code") {
                    (
                        answer.pointer("/error/code").cloned().unwrap_or(answer),
                        code.clone(),
                    )
                } else if request["op"] == "apply" {
                    (answer_ok(answer), expected["ok"].clone())
                } else {
                    (
                        answer_ok(answer)["digest"].clone(),
                        expected["ok"]["digest"].clone(),
                    )
                }
            }
            other => panic!("unknown case kind {other}"),
        };
        if got != want {
            mismatches.push(format!(
                "case {index} {request}\n  rust:   {got}\n  python: {want}"
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} mismatches:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

#[test]
fn empty_payloads_are_refused_not_dropped() {
    for answer in [
        wire::evaluate_relational(&json!({})),
        wire::evaluate_tsnf(&json!({})),
        wire::evaluate_micnf(&json!({})),
        wire::evaluate_finite_dpo(&json!({})),
    ] {
        assert!(answer["error"]["code"].is_string(), "{answer}");
    }
}
