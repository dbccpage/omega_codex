//! Integration tests for checks_g02::comparator and the Rust Testing Toolkit.

use checks_g02::comparator::{
    comparator_lean_driver, parse_comparator_config, parse_comparator_report,
    run_builtin_selftest_json, run_mutation_sensitivity_suite, scan_lean_bypass_hazards,
    scan_rust_test_quality, verify_double_run_deterministic_json,
};
use codex_check_common::repo_path;
use std::path::Path;

#[test]
fn test_comparator_config_rejects_bypass_configs() {
    let valid = r#"{
        "challenge_module": "Challenge.EndStatement",
        "solution_module": "Solution.EndStatement",
        "theorem_names": ["ThmA"],
        "definition_names": ["DefA"],
        "permitted_axioms": ["propext", "Quot.sound"],
        "enable_nanoda": false,
        "forbid_classical_choice": true,
        "require_non_vacuity": ["WitnessA"]
    }"#;
    let parsed = parse_comparator_config(valid).unwrap();
    assert_eq!(parsed.challenge_module, "Challenge.EndStatement");
    assert_eq!(parsed.require_non_vacuity, vec!["WitnessA".to_string()]);

    let contradiction = r#"{
        "challenge_module": "A",
        "solution_module": "B",
        "theorem_names": ["ThmA"],
        "permitted_axioms": ["Classical.choice"],
        "enable_nanoda": false,
        "forbid_classical_choice": true
    }"#;
    assert!(parse_comparator_config(contradiction).is_err());
}

#[test]
fn test_static_lean_bypass_scanner_catches_metaprogramming_hazards() {
    let hostile = r#"
        @[implemented_by BadImpl]
        def fastCheck : Nat := 0
        theorem fake : True := by native_decide
        axiom oracle_hack : False
        unsafe def badCast (x : Nat) : Bool := unsafeCast x
        -- sorry inside comment should not count toward sorries_or_admits
    "#;
    let scan = scan_lean_bypass_hazards(hostile, true);
    assert_eq!(scan.code_replacement_attrs, 1);
    assert_eq!(scan.native_decide_count, 1);
    assert_eq!(scan.custom_axioms_or_opaque, 1);
    assert_eq!(scan.unsafe_count, 2);
    assert_eq!(scan.sorries_or_admits, 0);
    assert!(scan.has_hard_hazard());
    assert!(!scan.is_core_clean());
}

#[test]
fn test_comparator_report_parser_rejects_sorryax_spoofs_and_choice_violations() {
    let cfg = parse_comparator_config(
        r#"{
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["T1"],
        "definition_names": ["D1"],
        "permitted_axioms": ["propext", "Quot.sound"],
        "enable_nanoda": false,
        "forbid_classical_choice": true,
        "require_non_vacuity": ["NV1"]
    }"#,
    )
    .unwrap();

    let nonce = "OMEGA-CMP-1234";
    let driver = comparator_lean_driver(&cfg, nonce);
    assert!(driver.contains("import Challenge"));
    assert!(driver.contains("import Solution"));
    assert!(driver.contains("collectAxioms"));

    let good = format!(
        "unrelated line\nOMEGA-CMP-OTHER\tTHM\tT1\tsorryAx\n{nonce}\tTHM\tT1\tpropext,Quot.sound\n{nonce}\tDEF\tD1\n{nonce}\tNV\tNV1\n{nonce}\tEND\tOK\n"
    );
    let rep = parse_comparator_report(&good, nonce, &cfg, false).unwrap();
    assert!(rep.passed);
    assert_eq!(rep.matched_theorems["T1"], vec!["propext".to_string(), "Quot.sound".to_string()]);

    let bad_sorry = format!("{nonce}\tTHM\tT1\tsorryAx\n{nonce}\tDEF\tD1\n{nonce}\tNV\tNV1\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_sorry, nonce, &cfg, false).is_err());

    let bad_choice = format!("{nonce}\tTHM\tT1\tClassical.choice\n{nonce}\tDEF\tD1\n{nonce}\tNV\tNV1\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_choice, nonce, &cfg, false).is_err());

    let missing_nv = format!("{nonce}\tTHM\tT1\tpropext\n{nonce}\tDEF\tD1\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&missing_nv, nonce, &cfg, false).is_err());
}

#[test]
fn test_mutation_sensitivity_suite_fails_on_unfalsifiable_check() {
    let tautology = |_x: &i64| -> Result<(), String> { Ok(()) };
    let res = run_mutation_sensitivity_suite(tautology, &10, &[("neg", -1, "negative")]);
    assert!(res.is_err(), "tautological check must be caught by surviving mutation");

    let summary_json = verify_double_run_deterministic_json(run_builtin_selftest_json).unwrap();
    assert!(!summary_json.0.is_empty());
}

#[test]
fn test_live_omega_and_tier1_challenge_surfaces() {
    let std_src = std::fs::read_to_string(repo_path("lean4/Computation/StandardTapeClasses.lean")).unwrap();
    let std_scan = scan_lean_bypass_hazards(&std_src, true);
    assert!(std_scan.is_core_clean(), "StandardTapeClasses must stay zero-Classical core clean: {:?}", std_scan);

    let end_path = repo_path("experiments/anthropic_math_ideas/3sum-apsp/EndStatement.lean");
    if end_path.is_file() {
        let end_src = std::fs::read_to_string(&end_path).unwrap();
        let end_scan = scan_lean_bypass_hazards(&end_src, false);
        assert!(end_scan.is_core_clean(), "3sum-apsp EndStatement.lean should have zero Mathlib/Classical markers");

        let end_cfg = parse_comparator_config(
            &std::fs::read_to_string(repo_path("experiments/anthropic_math_ideas/3sum-apsp/comparator-endstatement.json")).unwrap(),
        )
        .unwrap();
        assert!(end_cfg.enable_nanoda);
    }

    let log_challenge = Path::new(r"C:\Users\a343o\source\repos\math\lean\ComparatorChallenges\LogspaceEquality.lean");
    if log_challenge.is_file() {
        let log_src = std::fs::read_to_string(log_challenge).unwrap();
        let log_scan = scan_lean_bypass_hazards(&log_src, false);
        assert_eq!(log_scan.classical_markers, 0);
        assert_eq!(log_scan.noncomputable_markers, 0);
    }

    let own_test_src = std::fs::read_to_string(repo_path("code/rust/src/checks/checks_g02/tests/test_omega_comparator.rs")).unwrap();
    assert!(scan_rust_test_quality(&own_test_src).is_empty());
}
