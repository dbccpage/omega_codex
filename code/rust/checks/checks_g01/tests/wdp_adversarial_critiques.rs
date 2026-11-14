//! Tests for the critique tables. There was no Python test for the data module; these check
//! the data file's shape and the shape checker itself.

use checks_g01::*;
use serde_json::{json, Value};

fn data() -> Critiques {
    load().expect("data file loads")
}

#[test]
fn data_file_has_documented_shape() {
    let errs = shape_errors(&data());
    assert!(errs.is_empty(), "{errs:#?}");
}

#[test]
fn entry_counts_match_the_catalog() {
    // Both review tables cover the same 449 nodes.
    let c = data();
    assert_eq!(c.adv1.len(), 449);
    assert_eq!(c.adv2.len(), 449);
    assert_eq!(c.adv1.keys().collect::<Vec<_>>(), c.adv2.keys().collect::<Vec<_>>());
}

#[test]
fn data_file_bytes_match_the_conversion() {
    // LF-normalized bytes of the reviewed table. PR #106 relocated receipt
    // links after the last pin update: applying its 144 path mappings to the
    // 53b5e882 table reproduces current main's bytes exactly. Review additions
    // or link rewrites before updating this pin; do not regenerate the data.
    let bytes = std::fs::read(codex_check_common::repo_path(DATA_PATH)).unwrap();
    let lf: Vec<u8> = bytes.iter().copied().filter(|b| *b != b'\r').collect();
    assert_eq!(
        codex_check_common::sha256_hex(&lf),
        "7639cfec6ce303855b8686344cecb051bafcd66943dcc4c01c2de507af23b4ea"
    );
}

#[test]
fn every_id_is_a_dag_node() {
    let dag = codex_check_common::dag().unwrap();
    assert_eq!(ids_not_in_dag(&data(), &dag), Vec::<String>::new());
}

#[test]
fn no_forbidden_words_in_the_data() {
    assert_eq!(forbidden_hits(&data()), Vec::<(String, String)>::new());
}

#[test]
fn spot_values_survived_the_conversion() {
    let c = data();
    let s = c.adv1["DER-57"]["soundness"].as_str().unwrap();
    assert!(s.starts_with("Verified across 29 Lean theorems in GuardedScheduleTopology.lean"));
    let n = &c.adv2["DER-263"];
    assert_eq!(n["code"], "WDP-CLASSICAL-SHADOW-PHASE-BLIND-DESCENT");
    assert_eq!(n["current_coverage"]["lean_theorems_count"], 120);
    assert_eq!(n["current_coverage"]["incoming_edge_count"], 7);
    assert_eq!(n["current_coverage"]["standalone_python_mechanization"], true);
    assert_eq!(
        n["missing_mutation_tests"],
        json!(["Lean theorem removal tests on WitnessedDifference.ShadowPhaseBlindDescent."])
    );
}

#[test]
fn forbidden_matcher_follows_the_generator_pattern() {
    assert_eq!(forbidden_in("This PROVES it, clearly."), ["proves", "clearly"]);
    assert_eq!(forbidden_in("mathematically \n verifies"), ["mathematically verifies"]);
    assert_eq!(forbidden_in("True intelligence"), ["true intelligence"]);
    assert_eq!(forbidden_in("anthropic"), ["anthropic"]);
    // Whole words only, and a phrase needs whitespace alone between its words.
    assert!(forbidden_in("improves approved universality simply_put").is_empty());
    assert!(forbidden_in("mathematically, verifies; true-intelligence").is_empty());
}

fn small() -> Value {
    json!({
        "ADV1_WDP_CRITIQUES": {"DER-57": {
            "soundness": "a", "prose_vs_code": "b", "boundaries_assumptions": "c",
            "missing_unit": "d", "missing_integration": "e", "missing_e2e": "f", "missing_mutation": "g"}},
        "ADV2_WDP_NODES": {"DER-57": {
            "id": "DER-57", "code": "X", "layer": "L", "bucket": "DERIVED", "status_detail": "S", "title": "T",
            "current_coverage": {
                "lean_theorems_count": 1, "python_checks": [], "standalone_python_mechanization": false,
                "meta_validation_only": true, "incoming_edge_count": 0, "outgoing_edge_count": 0},
            "missing_unit_tests": ["u"], "missing_integration_tests": [],
            "missing_end_to_end_tests": [], "missing_mutation_tests": []}}
    })
}

#[test]
fn shape_checker_accepts_a_well_formed_table() {
    assert!(shape_errors(&from_value(&small()).unwrap()).is_empty());
}

#[test]
fn shape_checker_rejects_each_kind_of_damage() {
    let damaged = |edit: &dyn Fn(&mut Value)| {
        let mut v = small();
        edit(&mut v);
        shape_errors(&from_value(&v).unwrap())
    };
    let a1 = "ADV1_WDP_CRITIQUES";
    let a2 = "ADV2_WDP_NODES";
    assert!(!damaged(&|v| v[a1]["DER-57"]["soundness"] = json!("")).is_empty());
    assert!(!damaged(&|v| v[a1]["DER-57"]["soundness"] = json!(3)).is_empty());
    assert!(!damaged(&|v| {
        v[a1]["DER-57"].as_object_mut().unwrap().remove("missing_e2e");
    })
    .is_empty());
    assert!(!damaged(&|v| v[a1]["DER-57"]["extra"] = json!("x")).is_empty());
    assert!(!damaged(&|v| v[a1]["DER-58"] = v[a1]["DER-57"].clone()).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-58"] = v[a2]["DER-57"].clone()).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["id"] = json!("DER-58")).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["title"] = json!(" ")).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["missing_unit_tests"] = json!("u")).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["missing_unit_tests"] = json!([1])).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["current_coverage"]["lean_theorems_count"] = json!(-1)).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["current_coverage"]["meta_validation_only"] = json!(0)).is_empty());
    assert!(!damaged(&|v| v[a2]["DER-57"]["current_coverage"]["python_checks"] = json!([1])).is_empty());
    assert!(!damaged(&|v| {
        v[a2]["DER-57"]["current_coverage"].as_object_mut().unwrap().remove("outgoing_edge_count");
    })
    .is_empty());
}

#[test]
fn top_level_must_be_exactly_the_two_tables() {
    assert!(from_value(&json!({"ADV1_WDP_CRITIQUES": {}})).is_err());
    assert!(from_value(&json!({"ADV1_WDP_CRITIQUES": {}, "ADV2_WDP_NODES": []})).is_err());
    assert!(from_value(&json!({"ADV1_WDP_CRITIQUES": {}, "ADV2_WDP_NODES": {}, "x": {}})).is_err());
    assert!(from_value(&json!([])).is_err());
}

#[test]
fn dag_cross_checks_on_a_small_dag() {
    let c = from_value(&small()).unwrap();
    let dag = json!({"nodes": [
        {"id": "DER-57", "code": "X", "layer": "L", "bucket": "DERIVED", "status_detail": "S", "title": "other"},
        {"id": "DER-1", "code": "Y"}]});
    assert!(ids_not_in_dag(&c, &dag).is_empty());
    assert_eq!(dag_ids_without_critique(&c, &dag), ["DER-1"]);
    assert_eq!(dag_field_drift(&c, &dag), [("DER-57".to_string(), "title")]);
    assert_eq!(ids_not_in_dag(&c, &json!({"nodes": []})), ["DER-57"]);
}
