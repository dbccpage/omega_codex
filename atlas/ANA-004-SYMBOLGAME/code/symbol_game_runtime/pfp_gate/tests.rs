//! Golden parity with the Python gate it replaced. AuthorityEffect: None.

use super::*;

const GOLDEN: &str = include_str!("golden.v1.json");

/// Input nodes are clones of the request, so the extracted answer is compared directly.
fn check(case: &Value, result: &GateResult) {
    let want = &case["want"];
    assert_eq!(result.status, want["status"], "{case}");
    assert_eq!(json!(result.refusal_code), want["refusal_code"], "{case}");
    assert_eq!(result.reason, want["reason"], "{case}");
    assert_eq!(result.extracted.py_repr(), want["extracted_repr"], "{case}");
    assert_eq!(result.extracted.type_name, want["extracted_type"], "{case}");
}

#[test]
fn every_golden_case_matches_the_python_gate() {
    let golden: Value = serde_json::from_str(GOLDEN).unwrap();
    let cases = golden["cases"].as_array().unwrap();
    assert!(cases.len() > 100);
    for case in cases {
        let text = |key: &str| case[key].as_str().unwrap();
        let tree = |key: &str| PyVal::decode(&case[key], key).unwrap();
        match text("operation") {
            "evaluate_payload" => {
                let (expected, payload) = (tree("expected"), tree("payload"));
                let result = evaluate_candidate_payload(text("checker_id"), &expected, &payload);
                check(case, &result);
            }
            "negative_fixture" => {
                let payload = tree("payload");
                let result = evaluate_negative_fixture(
                    text("checker_id"),
                    text("mutation_kind"),
                    case["perturbed_prompt"].as_str(),
                    &payload,
                );
                check(case, &result);
            }
            "intermediate_witness" => {
                let (reasoning, bindings) = (tree("reasoning"), tree("bindings"));
                let result = verify_intermediate_witness(text("checker_id"), &reasoning, &bindings);
                check(case, &result);
            }
            "audit_prompt" => {
                let audit = audit_prompt_tokens(text("prompt"), text("checker_id"));
                let got = audit.map(|(status, code, reason)| {
                    json!({"status": status, "refusal_code": code, "reason": reason})
                });
                assert_eq!(json!(got), case["want"], "{case}");
            }
            "hype_scan" => {
                let got =
                    execute(&json!({"operation": "hype_scan", "text": text("text")})).unwrap();
                assert_eq!(got["matches"], case["want"], "{case}");
            }
            other => panic!("unknown golden operation {other}"),
        }
    }
}

#[test]
fn execute_refuses_malformed_requests() {
    assert!(execute(&json!({})).is_err());
    assert!(execute(&json!({"operation": "nope"})).is_err());
    assert!(
        execute(&json!({"operation": "audit_prompt", "prompt": 3, "checker_id": "x"})).is_err()
    );
    let bad_node = json!({"operation": "evaluate_payload", "checker_id": "x", "expected": {"t": "int", "v": "1.5"}, "payload": {"t": "none"}});
    assert!(execute(&bad_node).is_err());
}

#[test]
fn execute_answers_references_into_the_payload() {
    let request = json!({
        "operation": "evaluate_payload",
        "checker_id": "PFP-01-EXACT-LINALG",
        "expected": {"t": "int", "v": "3"},
        "payload": {"t": "dict", "v": [[{"t": "str", "v": "answer"}, {"t": "int", "v": "3"}]]},
    });
    let answer = execute(&request).unwrap();
    assert_eq!(answer["status"], "ACCEPTED");
    assert_eq!(
        answer["extracted_answer"],
        json!({"t": "ref", "root": "payload", "path": [0]})
    );
}
