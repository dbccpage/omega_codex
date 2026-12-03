//! Integration tests for checks_g02::comparator and the Rust Testing Toolkit.

use checks_g02::comparator::{
    comparator_lean_driver, module_import_closure, parse_comparator_config, parse_comparator_report,
    resolve_module_source, run_builtin_selftest_json, run_lean_comparator,
    run_mutation_sensitivity_suite, scan_lean_bypass_hazards, scan_rust_test_quality,
    verify_double_run_deterministic_json,
};
use checks_g02::tempdir::TempDir;
use codex_check_common::repo_path;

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
        private axiom oracle_hack : False
        unsafe def badCast (x : Nat) : Bool := unsafeCast x
        def okStr : String := "/- theorem hidden : False := by sorry -- -/"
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

    let eval_only = "#eval IO.println \"hi\"\n";
    let eval_scan = scan_lean_bypass_hazards(eval_only, false);
    assert!(eval_scan.io_eval_count >= 1);
    assert!(eval_scan.has_hard_hazard());
    assert!(!eval_scan.is_core_clean());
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
    let driver = comparator_lean_driver(&cfg, nonce).unwrap();
    assert!(driver.contains("importModules"));
    assert!(driver.contains("checkTheoremPair"));
    assert!(driver.contains("checkDefPair"));
    assert!(driver.contains("checkNonVacuityPair"));
    assert!(driver.contains("hasFalseHyp"));
    assert!(driver.contains("isTrivialWitnessType"));
    assert!(driver.contains("Lean.collectAxioms"));

    let mut bad_cfg = cfg.clone();
    bad_cfg.theorem_names = vec!["Not A Name".to_string()];
    assert!(comparator_lean_driver(&bad_cfg, nonce).is_err());

    let good = format!(
        "unrelated line\nOMEGA-CMP-OTHER\tTHM\tT1\tsorryAx\n{nonce}\tTHM\tT1\tpropext,Quot.sound\n{nonce}\tDEF\tD1\tpropext\n{nonce}\tNV\tNV1\t\n{nonce}\tEND\tOK\n"
    );
    let rep = parse_comparator_report(&good, nonce, &cfg, "sha_ch", "sha_sol", false).unwrap();
    assert!(rep.passed);
    assert_eq!(rep.matched_theorems["T1"], vec!["propext".to_string(), "Quot.sound".to_string()]);

    let bad_sorry = format!("{nonce}\tTHM\tT1\tsorryAx\n{nonce}\tDEF\tD1\t\n{nonce}\tNV\tNV1\t\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_sorry, nonce, &cfg, "sha_ch", "sha_sol", false).is_err());

    let bad_def_ax = format!("{nonce}\tTHM\tT1\tpropext\n{nonce}\tDEF\tD1\tsorryAx\n{nonce}\tNV\tNV1\t\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_def_ax, nonce, &cfg, "sha_ch", "sha_sol", false).is_err());

    let bad_nv_ax = format!("{nonce}\tTHM\tT1\tpropext\n{nonce}\tDEF\tD1\t\n{nonce}\tNV\tNV1\tClassical.choice\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_nv_ax, nonce, &cfg, "sha_ch", "sha_sol", false).is_err());

    let bad_choice = format!("{nonce}\tTHM\tT1\tClassical.choice\n{nonce}\tDEF\tD1\t\n{nonce}\tNV\tNV1\t\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&bad_choice, nonce, &cfg, "sha_ch", "sha_sol", false).is_err());

    let missing_nv = format!("{nonce}\tTHM\tT1\tpropext\n{nonce}\tDEF\tD1\t\n{nonce}\tEND\tOK\n");
    assert!(parse_comparator_report(&missing_nv, nonce, &cfg, "sha_ch", "sha_sol", false).is_err());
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
    let std_src = std::fs::read_to_string(repo_path("fm/lean/math/Computation/StandardTapeClasses.lean")).unwrap();
    let std_scan = scan_lean_bypass_hazards(&std_src, true);
    assert!(std_scan.is_core_clean(), "StandardTapeClasses must stay zero-Classical core clean: {:?}", std_scan);

    let missing = repo_path("experiments/anthropic_math_ideas/3sum-apsp/EndStatement.lean");
    let missing_read = std::fs::read_to_string(&missing);
    assert!(
        missing_read.is_err(),
        "EndStatement.lean is not in this commit; a missing file must not scan as success"
    );

    let own_test_src = std::fs::read_to_string(repo_path(
        "code/rust/checks/checks_g02/tests/test_omega_comparator.rs",
    ))
    .unwrap();
    assert!(scan_rust_test_quality(&own_test_src).is_empty());
}

#[test]
fn test_native_run_lean_comparator_kills_all_review_bypass_fixtures() {
    let tmp = TempDir::new("cmp-native-").unwrap();
    let ws = tmp.path();
    std::fs::create_dir_all(ws.join(".lake")).unwrap();
    std::fs::write(
        ws.join("lean-toolchain"),
        "leanprover/lean4:v4.33.0\n",
    )
    .unwrap();
    std::fs::write(
        ws.join("lakefile.toml"),
        "name = \"cmp_test\"\nversion = \"0.1.0\"\n\n[[lean_lib]]\nname = \"Spec\"\n\n[[lean_lib]]\nname = \"Challenge\"\n\n[[lean_lib]]\nname = \"Solution\"\n",
    )
    .unwrap();

    // Shared problem statement module
    std::fs::write(
        ws.join("Spec.lean"),
        "def targetProp (x : Nat) : Prop := x + 0 = x\ndef helper : Nat := 1\n",
    )
    .unwrap();

    let ch_src = "\
import Spec
def expectedNum : Nat := 37
theorem spec_ok (x : Nat) : targetProp x := by sorry
theorem witness_ok : ∃ n : Nat, n = 37 := by sorry
theorem trivial_nv : True := by sorry
";
    std::fs::write(ws.join("Challenge.lean"), ch_src).unwrap();

    // Baseline clean solution
    let good_sol = "\
import Spec
def expectedNum : Nat := 37
theorem spec_ok (y : Nat) : targetProp y := Nat.add_zero y
theorem witness_ok : ∃ n : Nat, n = 37 := ⟨37, rfl⟩
";
    std::fs::write(ws.join("Solution.lean"), good_sol).unwrap();
    assert!(resolve_module_source(ws, "Solution").is_some());

    let good_cfg = parse_comparator_config(
        r#"{
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["spec_ok"],
            "definition_names": ["expectedNum"],
            "permitted_axioms": [],
            "enable_nanoda": false,
            "forbid_classical_choice": true,
            "require_non_vacuity": ["witness_ok"]
        }"#,
    )
    .unwrap();

    let ok_rep = run_lean_comparator(ws, &good_cfg).unwrap();
    assert!(ok_rep.passed);
    assert_eq!(ok_rep.matched_theorems["spec_ok"], Vec::<String>::new());
    assert_eq!(ok_rep.matched_definitions["expectedNum"], Vec::<String>::new());
    assert_eq!(ok_rep.checked_non_vacuity["witness_ok"], Vec::<String>::new());

    // Editing Solution root without changing imports must change solution_root_sha256 (even if spec helper unchanged)
    let closure_before = module_import_closure(ws, "Solution");
    let good_alt_sol = "\
import Spec
def expectedNum : Nat := 37
theorem spec_ok (z : Nat) : targetProp z := Nat.add_zero z
theorem witness_ok : ∃ n : Nat, n = 37 := ⟨37, rfl⟩
";
    std::fs::write(ws.join("Solution.lean"), good_alt_sol).unwrap();
    assert_eq!(module_import_closure(ws, "Solution"), closure_before);
    let alt_rep = run_lean_comparator(ws, &good_cfg).unwrap();
    assert_ne!(alt_rep.solution_root_sha256, ok_rep.solution_root_sha256);

    // 1. Empty solution must fail (Challenge theorem must NOT masquerade as Solution theorem!)
    std::fs::write(ws.join("Solution.lean"), "import Spec\n").unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "empty solution must fail");

    // 2. Solution importing Challenge must fail
    std::fs::write(ws.join("Solution.lean"), "import Challenge\n").unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "importing Challenge must fail");

    // 3. Def masquerading as theorem must fail
    std::fs::write(
        ws.join("Solution.lean"),
        "import Spec\ndef expectedNum : Nat := 37\ndef spec_ok : Nat := 37\ntheorem witness_ok : ∃ n : Nat, n = 37 := ⟨37, rfl⟩\n",
    )
    .unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "def in theorem_names must fail");

    // 4. Wrong theorem statement must fail
    std::fs::write(
        ws.join("Solution.lean"),
        "import Spec\ndef expectedNum : Nat := 37\ntheorem spec_ok (x : Nat) : x = x := rfl\ntheorem witness_ok : ∃ n : Nat, n = 37 := ⟨37, rfl⟩\n",
    )
    .unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "wrong theorem statement must fail");

    // 5. Wrong definition value must fail
    std::fs::write(
        ws.join("Solution.lean"),
        "import Spec\ndef expectedNum : Nat := 38\ntheorem spec_ok (x : Nat) : targetProp x := Nat.add_zero x\ntheorem witness_ok : ∃ n : Nat, n = 37 := ⟨37, rfl⟩\n",
    )
    .unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "wrong def value must fail");

    // 6. Custom axiom / private axiom on witness or source must fail pre-execution scan
    std::fs::write(
        ws.join("Solution.lean"),
        "import Spec\ndef expectedNum : Nat := 37\ntheorem spec_ok (x : Nat) : targetProp x := Nat.add_zero x\nprivate axiom invented : False\ntheorem witness_ok : ∃ n : Nat, n = 37 := False.elim invented\n",
    )
    .unwrap();
    let ax_err = run_lean_comparator(ws, &good_cfg).unwrap_err();
    assert!(ax_err.contains("bypass"), "unexpected error: {ax_err}");

    // 6b. Quot.sound hidden in non-vacuity witness without being permitted must be caught by CollectAxioms on NV
    let quot_sol = "\
import Spec
def expectedNum : Nat := 37
theorem spec_ok (x : Nat) : targetProp x := Nat.add_zero x
theorem witness_ok : ∃ n : Nat, n = 37 := by
  have _q : Quot.mk (fun _ _ : Nat => True) 0 = Quot.mk (fun _ _ : Nat => True) 1 := Quot.sound trivial
  exact ⟨37, rfl⟩
";
    std::fs::write(ws.join("Solution.lean"), quot_sol).unwrap();
    let quot_err = run_lean_comparator(ws, &good_cfg).unwrap_err();
    assert!(
        quot_err.contains("Quot.sound"),
        "unexpected error for disallowed Quot.sound in NV: {quot_err}"
    );

    // 7. Trivial True non-vacuity witness must fail
    std::fs::write(ws.join("Solution.lean"), good_sol.to_string() + "theorem trivial_nv : True := True.intro\n").unwrap();
    let nv_cfg = parse_comparator_config(
        r#"{
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["spec_ok"],
            "definition_names": ["expectedNum"],
            "permitted_axioms": [],
            "enable_nanoda": false,
            "forbid_classical_choice": true,
            "require_non_vacuity": ["trivial_nv"]
        }"#,
    )
    .unwrap();
    assert!(run_lean_comparator(ws, &nv_cfg).is_err(), "trivial True witness must fail");

    // 8. Missing source file must fail explicitly
    std::fs::remove_file(ws.join("Challenge.lean")).unwrap();
    assert!(run_lean_comparator(ws, &good_cfg).is_err(), "missing challenge source must fail");
}
