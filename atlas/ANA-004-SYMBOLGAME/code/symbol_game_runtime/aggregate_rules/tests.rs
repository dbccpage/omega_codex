//! Golden parity with the Python decision cores, frozen before the port.
//!
//! AuthorityEffect: None.

use serde_json::Value;

use super::*;

fn goldens(text: &str) -> Value {
    serde_json::from_str(text).expect("golden fixture is JSON")
}

fn cases<'a>(fixture: &'a Value, key: &str) -> &'a Vec<Value> {
    let rows = fixture[key].as_array().expect("golden rows");
    assert!(rows.len() > 20, "golden set {key} is too small");
    rows
}

#[test]
fn code_change_rules_match_python_goldens() {
    let fixture = goldens(include_str!("code_change_goldens.json"));
    for (index, case) in cases(&fixture, "rules").iter().enumerate() {
        let request: CodeChangeRulesRequestV1 =
            serde_json::from_value(case["request"].clone()).expect("request decodes");
        let answer = evaluate_code_change_rules(&request).to_json();
        assert_eq!(answer, case["response"], "code-change golden case {index}");
    }
}

#[test]
fn code_change_terminal_matches_python_goldens() {
    let fixture = goldens(include_str!("code_change_goldens.json"));
    for (index, case) in cases(&fixture, "terminal").iter().enumerate() {
        let request: CodeChangeTerminalRequestV1 =
            serde_json::from_value(case["request"].clone()).expect("request decodes");
        let terminal = derive_code_change_terminal(&request);
        assert_eq!(
            terminal, case["response"]["terminal_status"],
            "terminal case {index}"
        );
    }
}

#[test]
fn llm_turn_rules_match_python_goldens() {
    let fixture = goldens(include_str!("llm_turn_goldens.json"));
    for (index, case) in cases(&fixture, "rules").iter().enumerate() {
        let request: LlmTurnRulesRequestV1 =
            serde_json::from_value(case["request"].clone()).expect("request decodes");
        let answer = evaluate_llm_turn_rules(&request).expect("request is well formed");
        assert_eq!(
            answer.to_json(),
            case["response"],
            "llm-turn golden case {index}"
        );
    }
}

#[test]
fn llm_turn_terminal_matches_python_goldens() {
    let fixture = goldens(include_str!("llm_turn_goldens.json"));
    for (index, case) in cases(&fixture, "terminal").iter().enumerate() {
        let request: LlmTurnTerminalRequestV1 =
            serde_json::from_value(case["request"].clone()).expect("request decodes");
        let terminal = derive_llm_turn_terminal(&request);
        assert_eq!(
            terminal, case["response"]["terminal_status"],
            "terminal case {index}"
        );
    }
}

#[test]
fn python_strip_includes_the_separator_controls() {
    assert_eq!(python_strip("\u{1c}\t key \u{1f}"), "key");
    assert_eq!(python_strip("\u{200b}x"), "\u{200b}x");
}

#[test]
fn a_verified_terminal_is_never_derived() {
    let request = CodeChangeTerminalRequestV1 {
        refusals: Vec::new(),
        open_obstruction_ids: Vec::new(),
        has_candidate: true,
        has_patch: true,
        has_attempt: true,
    };
    assert_eq!(derive_code_change_terminal(&request), "TransportValidated");
}

#[test]
fn malformed_content_hex_is_a_host_error() {
    let mut request: LlmTurnRulesRequestV1 = serde_json::from_value(
        cases(&goldens(include_str!("llm_turn_goldens.json")), "rules")[0]["request"].clone(),
    )
    .expect("request decodes");
    request.content_bytes_hex = Some("zz".to_owned());
    assert!(evaluate_llm_turn_rules(&request).is_err());
}
