//! Golden parity for the MSS-N tower grammar and stage table. AuthorityEffect: None.
//!
//! The fixture was written by the PFP Python `grammar.parse`, `parser.parse_packet`,
//! `registry.STAGES` and `sn_core` before they moved here.

use super::*;
use serde_json::Value;

const GOLDEN: &str = include_str!("../../tests/symbol_game/fixtures/pfp_tower_golden.json");

fn golden() -> Value {
    serde_json::from_str(GOLDEN).expect("golden fixture is JSON")
}

fn answer(text: &str, profile: Profile) -> Value {
    match parse(text, profile) {
        Ok(packet) => {
            let mut active = serde_json::Map::new();
            for level in [0i64, 1, 7] {
                let value = match is_active_at_level(&packet, level) {
                    Ok(flag) => json!(flag),
                    Err(error) => json!({ "error": error }),
                };
                active.insert(level.to_string(), value);
            }
            json!({
                "ok": true,
                "packet": to_json(&packet),
                "wire": serialize(&packet),
                "active": active,
            })
        }
        Err(error) => json!({
            "ok": false,
            "kind": error.kind,
            "message": format!("{} (at position {}): {}", error.message, error.position, error.reason),
            "reason": error.reason,
            "position": error.position,
        }),
    }
}

#[test]
fn every_golden_parse_case_matches_the_python_answer() {
    let doc = golden();
    let cases = doc["parse_cases"].as_array().expect("cases");
    assert!(cases.len() >= 70);
    for case in cases {
        let text = case["text"].as_str().expect("text");
        for (name, profile) in [("grammar", Profile::Grammar), ("wire", Profile::Wire)] {
            assert_eq!(
                answer(text, profile),
                case[name],
                "{name} profile on {text:?}"
            );
        }
    }
}

#[test]
fn the_stage_table_matches_the_python_catalogue() {
    let doc = golden();
    let rows = stages_json().expect("pinned table");
    assert_eq!(rows["stages"], doc["stages"]);
}

#[test]
fn the_sn_checks_match_the_python_models() {
    use crate::mssn_sn_stages as sn;
    let doc = golden();
    let want = &doc["sn"];
    assert_eq!(json!(sn::ground_inertia()), want["ground_inertia"]);
    assert_eq!(
        json!(sn::subsingleton("token_alpha")),
        want["subsingleton_token_alpha"]
    );
    assert_eq!(
        json!(sn::set_equivalence("a", "b")),
        want["set_equivalence_a_b"]
    );
    for row in want["separation"].as_array().unwrap() {
        let (u, v) = (row[0].as_str().unwrap(), row[1].as_str().unwrap());
        assert_eq!(json!(sn::separation(u, v)), row[2], "{u} {v}");
    }
    for row in want["orbit_closure"].as_array().unwrap() {
        let vertices: Vec<&str> = row[0]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap())
            .collect();
        assert_eq!(json!(sn::orbit_closure(&vertices)), row[1]);
    }
    assert_eq!(
        json!(sn::lift_orientation("u", "v", "w")),
        want["lift_orientation_u_v_w"]
    );
    assert_eq!(
        json!(sn::retraction_identity(42)),
        want["retraction_identity_42"]
    );
}

#[test]
fn deep_nesting_is_refused_without_overflow() {
    let deep = format!("{}<>{}", "op<".repeat(5000), ">".repeat(5000));
    let error = parse(&deep, Profile::Grammar).unwrap_err();
    assert_eq!(error.kind, "depth");
    let ok = format!("{}<>{}", "op<".repeat(64), ">".repeat(64));
    assert_eq!(serialize(&parse(&ok, Profile::Wire).unwrap()), ok);
}

#[test]
fn python_repr_escapes_hidden_characters() {
    assert_eq!(py_repr("\u{200b}"), "'\\u200b'");
    assert_eq!(py_repr("\u{a0}"), "'\\xa0'");
    assert_eq!(py_repr("é"), "'é'");
    assert_eq!(py_repr("a'\"b"), "'a\\'\"b'");
}
