//! E16 exact source statements, four-class quotient and false-key controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIBoolKeyMinimality"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIBoolKeyMinimality.lean",
        "LggrE16Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("three_distinct_not_reflexive", "theorem three_pairwise_distinct_diagnostic_classes :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel\n          allGreenTriple localRedGlobalRedTriple ∧\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel\n          lggrTriple localRedGlobalRedTriple := by\n  change ¬ sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true ∧\n    ¬ sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true ∧\n    ¬ sameDiagnosticDashboardDiff lggrTriple localRedGlobalRedTriple = true\n  decide", "theorem three_pairwise_distinct_diagnostic_classes :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple allGreenTriple ∧\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel\n          allGreenTriple localRedGlobalRedTriple ∧\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel\n          lggrTriple localRedGlobalRedTriple := by\n  change ¬ sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true ∧\n    ¬ sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true ∧\n    ¬ sameDiagnosticDashboardDiff lggrTriple localRedGlobalRedTriple = true\n  decide"),
    ("source_no_boolean_key", "theorem bool_dashboard_cannot_be_exact_diagnostic_dashboard :\n    ¬ (∃ f : EvalTriple → Bool,\n        ∀ x y : EvalTriple,\n          (f x = f y ↔\n            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by\n  intro ⟨f,hf⟩\n  obtain ⟨h1,h2,h3⟩ := three_pairwise_distinct_diagnostic_classes\n  rcases EvaluatorGluingDefect.pigeon_three (f allGreenTriple) (f lggrTriple) (f localRedGlobalRedTriple) with h | h | h\n  · exact h1 ((hf _ _).mp h)\n  · exact h2 ((hf _ _).mp h)\n  · exact h3 ((hf _ _).mp h)", "theorem bool_dashboard_cannot_be_exact_diagnostic_dashboard :\n    (∃ f : EvalTriple → Bool,\n        ∀ x y : EvalTriple,\n          (f x = f y ↔\n            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by\n  intro ⟨f,hf⟩\n  obtain ⟨h1,h2,h3⟩ := three_pairwise_distinct_diagnostic_classes\n  rcases EvaluatorGluingDefect.pigeon_three (f allGreenTriple) (f lggrTriple) (f localRedGlobalRedTriple) with h | h | h\n  · exact h1 ((hf _ _).mp h)\n  · exact h2 ((hf _ _).mp h)\n  · exact h3 ((hf _ _).mp h)"),
    ("source_every_boolean_key_fails", "theorem exact_diagnostic_dashboard_needs_non_bool_key :\n    ∀ f : EvalTriple → Bool,\n      ¬ (∀ x y : EvalTriple,\n          (f x = f y ↔\n            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by\n  intro f hf\n  exact bool_dashboard_cannot_be_exact_diagnostic_dashboard ⟨f, hf⟩", "theorem exact_diagnostic_dashboard_needs_non_bool_key :\n    ∀ f : EvalTriple → Bool,\n      (∀ x y : EvalTriple,\n          (f x = f y ↔\n            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by\n  intro f hf\n  exact bool_dashboard_cannot_be_exact_diagnostic_dashboard ⟨f, hf⟩"),
    ("published_root_no_key", "theorem E16_bool_dashboard_cannot_be_exact :\n    ¬ ∃ key : EvalTriple → Bool,\n      ∀ x y : EvalTriple, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=\n  bool_dashboard_cannot_be_exact_diagnostic_dashboard", "theorem E16_bool_dashboard_cannot_be_exact :\n    ∃ key : EvalTriple → Bool,\n      ∀ x y : EvalTriple, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=\n  bool_dashboard_cannot_be_exact_diagnostic_dashboard"),
    ("named_witness_exact", "theorem named_witness_correspondence :\n    toOmega allGreenTriple = EvaluatorGluingDefect.tAllGreen ∧\n    toOmega lggrTriple = EvaluatorGluingDefect.tLggr ∧\n    toOmega localRedGlobalRedTriple = EvaluatorGluingDefect.tRed := ⟨rfl,rfl,rfl⟩", "theorem named_witness_correspondence :\n    toOmega allGreenTriple = EvaluatorGluingDefect.tPgd ∧\n    toOmega lggrTriple = EvaluatorGluingDefect.tLggr ∧\n    toOmega localRedGlobalRedTriple = EvaluatorGluingDefect.tRed := ⟨rfl,rfl,rfl⟩"),
    ("omega_distinct_not_reflexive", "theorem three_classes_via_omega :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple localRedGlobalRedTriple ∧\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel lggrTriple localRedGlobalRedTriple := by\n  obtain ⟨h1,h2,h3⟩ := EvaluatorGluingDefect.three_distinct_diag_classes\n  exact ⟨fun h => h1 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),\n    fun h => h2 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),\n    fun h => h3 ((LggrIDiagnosticQuotient.source_relation _ _).mp h)⟩", "theorem three_classes_via_omega :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple allGreenTriple ∧\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple localRedGlobalRedTriple ∧\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel lggrTriple localRedGlobalRedTriple := by\n  obtain ⟨h1,h2,h3⟩ := EvaluatorGluingDefect.three_distinct_diag_classes\n  exact ⟨fun h => h1 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),\n    fun h => h2 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),\n    fun h => h3 ((LggrIDiagnosticQuotient.source_relation _ _).mp h)⟩"),
    ("omega_no_bool", "theorem source_no_bool_key_via_omega :\n    ¬ ∃ key : EvalTriple → Bool, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  intro ⟨key,h⟩\n  apply EvaluatorGluingDefect.no_bool_key_exact\n  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩\n  intro x y\n  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans\n    (LggrIDiagnosticQuotient.source_relation _ _)\n  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh\n  simpa only [LggrILocalQuotient.to_fromOmega] using hh", "theorem source_no_bool_key_via_omega :\n    ∃ key : EvalTriple → Bool, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  intro ⟨key,h⟩\n  apply EvaluatorGluingDefect.no_bool_key_exact\n  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩\n  intro x y\n  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans\n    (LggrIDiagnosticQuotient.source_relation _ _)\n  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh\n  simpa only [LggrILocalQuotient.to_fromOmega] using hh"),
    ("omega_no_three", "theorem source_no_three_key_via_omega :\n    ¬ ∃ key : EvalTriple → Fin 3, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  intro ⟨key,h⟩\n  apply EvaluatorGluingDefect.no_three_valued_key_exact\n  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩\n  intro x y\n  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans\n    (LggrIDiagnosticQuotient.source_relation _ _)\n  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh\n  simpa only [LggrILocalQuotient.to_fromOmega] using hh", "theorem source_no_three_key_via_omega :\n    ∃ key : EvalTriple → Fin 3, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  intro ⟨key,h⟩\n  apply EvaluatorGluingDefect.no_three_valued_key_exact\n  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩\n  intro x y\n  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans\n    (LggrIDiagnosticQuotient.source_relation _ _)\n  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =\n    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh\n  simpa only [LggrILocalQuotient.to_fromOmega] using hh"),
    ("four_key_iff", "theorem source_key4_exact (x y : EvalTriple) :\n    sourceKey4 x = sourceKey4 y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=\n  (EvaluatorGluingDefect.key4_exact (toOmega x) (toOmega y)).trans (LggrIDiagnosticQuotient.source_relation x y).symm", "theorem source_key4_exact (x y : EvalTriple) :\n    sourceKey4 x = sourceKey4 y ↔ ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=\n  (EvaluatorGluingDefect.key4_exact (toOmega x) (toOmega y)).trans (LggrIDiagnosticQuotient.source_relation x y).symm"),
    ("representatives_not_constant", "theorem key_representative_roundtrip (k : Fin 4) : sourceKey4 (keyRepresentative k) = k := by\n  revert k\n  decide", "theorem key_representative_roundtrip (k : Fin 4) : sourceKey4 (keyRepresentative k) = (0 : Fin 4) := by\n  revert k\n  decide"),
    ("source_factor_not_constant", "theorem key_factor_mk (x : EvalTriple) :\n    sourceKeyFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = sourceKey4 x := rfl", "theorem key_factor_mk (x : EvalTriple) :\n    sourceKeyFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = (0 : Fin 4) := rfl"),
    ("right_inverse_not_constant", "theorem key_factor_right_inverse (k : Fin 4) : sourceKeyFactor (classForKey k) = k :=\n  key_representative_roundtrip k", "theorem key_factor_right_inverse (k : Fin 4) : sourceKeyFactor (classForKey k) = (0 : Fin 4) :=\n  key_representative_roundtrip k"),
    ("left_inverse_not_constant", "theorem key_factor_left_inverse (q : SourceQuotient) : classForKey (sourceKeyFactor q) = q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  apply Quotient.sound\n  apply (source_key4_exact _ _).mp\n  exact key_representative_roundtrip (sourceKey4 x)", "theorem key_factor_left_inverse (q : SourceQuotient) : classForKey 0 = q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  apply Quotient.sound\n  apply (source_key4_exact _ _).mp\n  exact key_representative_roundtrip (sourceKey4 x)"),
    ("representatives_require_distinct_keys", "theorem representatives_distinct (k l : Fin 4) (h : k ≠ l) :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel (keyRepresentative k) (keyRepresentative l) := by\n  intro hz\n  have hh := (source_key4_exact _ _).mpr hz\n  rw [key_representative_roundtrip,key_representative_roundtrip] at hh\n  exact h hh", "theorem representatives_distinct (k l : Fin 4) (h : k = l) :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel (keyRepresentative k) (keyRepresentative l) := by\n  intro hz\n  have hh := (source_key4_exact _ _).mpr hz\n  rw [key_representative_roundtrip,key_representative_roundtrip] at hh\n  exact h hh"),
    ("factor_unique", "theorem source_key_factor_unique (F : SourceQuotient → Fin 4)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = sourceKey4 x) :\n    F = sourceKeyFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) sourceKey4\n    (fun x y h => (source_key4_exact x y).mpr h) F hF", "theorem source_key_factor_unique (F : SourceQuotient → Fin 4)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = sourceKey4 x) :\n    F ≠ sourceKeyFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) sourceKey4\n    (fun x y h => (source_key4_exact x y).mpr h) F hF"),
    ("omega_factor_not_constant", "theorem omega_key_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :\n    omegaKeyFactor (Quotient.mk omegaDiagnosticSetoid x) = EvaluatorGluingDefect.key4 x := rfl", "theorem omega_key_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :\n    omegaKeyFactor (Quotient.mk omegaDiagnosticSetoid x) = (0 : Fin 4) := rfl"),
    ("factor_correspondence", "theorem key_factor_correspondence (q : SourceQuotient) :\n    sourceKeyFactor q = omegaKeyFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem key_factor_correspondence (q : SourceQuotient) :\n    sourceKeyFactor q ≠ omegaKeyFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("quotient_no_boolean_key", "theorem quotient_no_bool_key :\n    ¬ ∃ f : SourceQuotient → Bool, ∀ q r, f q = f r ↔ q = r := by\n  intro ⟨f,h⟩\n  apply source_no_bool_key_via_omega\n  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩\n  intro x y\n  constructor\n  · intro hh\n    exact Quotient.exact ((h _ _).mp hh)\n  · intro hh\n    exact (h _ _).mpr (Quotient.sound hh)", "theorem quotient_no_bool_key :\n    ∃ f : SourceQuotient → Bool, ∀ q r, f q = f r ↔ q = r := by\n  intro ⟨f,h⟩\n  apply source_no_bool_key_via_omega\n  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩\n  intro x y\n  constructor\n  · intro hh\n    exact Quotient.exact ((h _ _).mp hh)\n  · intro hh\n    exact (h _ _).mpr (Quotient.sound hh)"),
    ("quotient_no_three_key", "theorem quotient_no_three_key :\n    ¬ ∃ f : SourceQuotient → Fin 3, ∀ q r, f q = f r ↔ q = r := by\n  intro ⟨f,h⟩\n  apply source_no_three_key_via_omega\n  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩\n  intro x y\n  constructor\n  · intro hh\n    exact Quotient.exact ((h _ _).mp hh)\n  · intro hh\n    exact (h _ _).mpr (Quotient.sound hh)", "theorem quotient_no_three_key :\n    ∃ f : SourceQuotient → Fin 3, ∀ q r, f q = f r ↔ q = r := by\n  intro ⟨f,h⟩\n  apply source_no_three_key_via_omega\n  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩\n  intro x y\n  constructor\n  · intro hh\n    exact Quotient.exact ((h _ _).mp hh)\n  · intro hh\n    exact (h _ _).mpr (Quotient.sound hh)"),
];
#[test]
fn e16_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e16_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e16_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e16_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_bool_key_source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        m["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    for p in m["preserved_files"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap()),
            p["sha256"].as_str().unwrap()
        );
    }
    let target = norm("lean4/WitnessedDifference/LggrIBoolKeyMinimality.lean");
    for b in m["reused_source_blocks"].as_array().unwrap() {
        let s = b["text_lf"].as_str().unwrap();
        assert_eq!(sha256_hex(s.as_bytes()), b["sha256_lf"].as_str().unwrap());
        assert!(norm(b["source_destination"].as_str().unwrap()).contains(s));
        assert!(target.contains(s));
    }
    for key in [
        "checked_inputs",
        "remote_source_matches",
        "bridge_source_matches",
    ] {
        for p in m[key].as_array().unwrap() {
            assert_eq!(
                sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
                p["sha256_lf"].as_str().unwrap()
            );
        }
    }
    let old = &m["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old["path"].as_str().unwrap())).unwrap()),
        old["sha256"].as_str().unwrap()
    );
    for proof in [
        "EvaluatorGluingDefect.no_bool_key_exact",
        "EvaluatorGluingDefect.no_three_valued_key_exact",
        "EvaluatorGluingDefect.key4_exact",
    ] {
        assert!(target.contains(proof));
    }
    for a in m["adapted_source_declarations"].as_array().unwrap() {
        let original = a["original_text_lf"].as_str().unwrap();
        let replacement = a["replacement_text_lf"].as_str().unwrap();
        let statement = a["statement_lf"].as_str().unwrap();
        assert_eq!(
            sha256_hex(original.as_bytes()),
            a["original_sha256_lf"].as_str().unwrap()
        );
        assert!(norm(a["source_destination"].as_str().unwrap()).contains(original));
        assert!(norm(a["audit_replay"]["source"].as_str().unwrap()).contains(original));
        assert!(target.contains(replacement));
        assert_eq!(original.split(":=").next().unwrap().trim_end(), statement);
        assert_eq!(
            replacement.split(":=").next().unwrap().trim_end(),
            statement
        );
    }
    let audit = &m["archived_source_audit"];
    let full = audit["full_leaf_text_lf"].as_str().unwrap();
    assert_eq!(
        sha256_hex(full.as_bytes()),
        audit["full_leaf_sha256_lf"].as_str().unwrap()
    );
    assert!(norm(audit["source_destination"].as_str().unwrap()).contains(full));
    assert!(norm(audit["replay_source"].as_str().unwrap()).contains(full));
    for fixture in m["comparison_fixtures"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, fixture["path"].as_str().unwrap())).unwrap()),
            fixture["sha256_raw"].as_str().unwrap()
        );
    }
    let receipt: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("dag/derivations/09_information/der_9120/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 19);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
