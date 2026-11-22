//! E8 exact statement and source custody, including its explicit constructive proof replacement.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrISignedBalance"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrISignedBalance.lean",
        "LggrE8Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("omega_sign", "theorem source_signed_balance_from_omega (samples : List EvalTriple) :\n    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) := by\n  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_pgd,source_class_count samples _ _ source_ngd]\n  exact EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd (samples.map toOmega)", "theorem source_signed_balance_from_omega (samples : List EvalTriple) :\n    deltaSum samples = (classCount isNGDTriple samples : Int) - (classCount isPGDTriple samples : Int) := by\n  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_pgd,source_class_count samples _ _ source_ngd]\n  exact EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd (samples.map toOmega)"),
    ("omega_zero", "theorem source_zero_balance_from_omega (samples : List EvalTriple) :\n    deltaSum samples = 0 ↔ classCount isNGDTriple samples = classCount isPGDTriple samples := by\n  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_ngd,source_class_count samples _ _ source_pgd]\n  exact EvaluatorGluingDefect.sumDelta_zero_iff_balance (samples.map toOmega)", "theorem source_zero_balance_from_omega (samples : List EvalTriple) :\n    deltaSum samples = 0 ↔ classCount isNGDTriple samples ≠ classCount isPGDTriple samples := by\n  rw [LggrICountGap.source_delta_sum,source_class_count samples _ _ source_ngd,source_class_count samples _ _ source_pgd]\n  exact EvaluatorGluingDefect.sumDelta_zero_iff_balance (samples.map toOmega)"),
    ("cons_sign", "theorem deltaSum_cons (x : EvalTriple) (xs : List EvalTriple) :\n    deltaSum (x :: xs) = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by\n  rfl", "theorem deltaSum_cons (x : EvalTriple) (xs : List EvalTriple) :\n    deltaSum (x :: xs) = deltaEval x.e1 x.e2 x.eg - deltaSum xs := by\n  rfl"),
    ("local_cons_twice", "theorem localPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :\n    localPassCount (x :: xs) =\n      (if isLocalGreenTriple x then 1 else 0) + localPassCount xs := by\n  rfl", "theorem localPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :\n    localPassCount (x :: xs) =\n      (if isLocalGreenTriple x then 2 else 0) + localPassCount xs := by\n  rfl"),
    ("global_cons_twice", "theorem globalPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :\n    globalPassCount (x :: xs) =\n      (if isGlobalGreenTriple x then 1 else 0) + globalPassCount xs := by\n  rfl", "theorem globalPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :\n    globalPassCount (x :: xs) =\n      (if isGlobalGreenTriple x then 2 else 0) + globalPassCount xs := by\n  rfl"),
    ("pointwise_addition", "theorem pointwise_delta_eq_pgd_minus_ngd_indicator (t : EvalTriple) :\n    deltaEval t.e1 t.e2 t.eg =\n      (if isPGDTriple t then (1 : Int) else 0) -\n        (if isNGDTriple t then (1 : Int) else 0) := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide", "theorem pointwise_delta_eq_pgd_minus_ngd_indicator (t : EvalTriple) :\n    deltaEval t.e1 t.e2 t.eg =\n      (if isPGDTriple t then (1 : Int) else 0) +\n        (if isNGDTriple t then (1 : Int) else 0) := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide"),
    ("pointwise_gap_addition", "theorem pointwise_global_minus_local_indicator_eq_delta (t : EvalTriple) :\n    (if isGlobalGreenTriple t then (1 : Int) else 0) -\n        (if isLocalGreenTriple t then (1 : Int) else 0) =\n      deltaEval t.e1 t.e2 t.eg := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide", "theorem pointwise_global_minus_local_indicator_eq_delta (t : EvalTriple) :\n    (if isGlobalGreenTriple t then (1 : Int) else 0) +\n        (if isLocalGreenTriple t then (1 : Int) else 0) =\n      deltaEval t.e1 t.e2 t.eg := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide"),
    ("source_balance_addition", "theorem delta_sum_eq_pgd_count_minus_ngd_count\n    (samples : List EvalTriple) :\n    deltaSum samples =\n      (classCount isPGDTriple samples : Int) -\n        (classCount isNGDTriple samples : Int) :=\n  WitnessedDifference.LggrISignedBalance.source_signed_balance_from_omega samples", "theorem delta_sum_eq_pgd_count_minus_ngd_count\n    (samples : List EvalTriple) :\n    deltaSum samples =\n      (classCount isPGDTriple samples : Int) +\n        (classCount isNGDTriple samples : Int) :=\n  WitnessedDifference.LggrISignedBalance.source_signed_balance_from_omega samples"),
    ("source_gap_addition", "theorem global_minus_local_count_eq_delta_sum\n    (samples : List EvalTriple) :\n    (globalPassCount samples : Int) - (localPassCount samples : Int) =\n      deltaSum samples :=\n  WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum samples", "theorem global_minus_local_count_eq_delta_sum\n    (samples : List EvalTriple) :\n    (globalPassCount samples : Int) + (localPassCount samples : Int) =\n      deltaSum samples :=\n  WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum samples"),
    ("corollary_balance_addition", "theorem global_minus_local_count_eq_pgd_minus_ngd\n    (samples : List EvalTriple) :\n    (globalPassCount samples : Int) - (localPassCount samples : Int) =\n      (classCount isPGDTriple samples : Int) -\n        (classCount isNGDTriple samples : Int) := by\n  rw [\n    global_minus_local_count_eq_delta_sum,\n    delta_sum_eq_pgd_count_minus_ngd_count\n  ]", "theorem global_minus_local_count_eq_pgd_minus_ngd\n    (samples : List EvalTriple) :\n    (globalPassCount samples : Int) - (localPassCount samples : Int) =\n      (classCount isPGDTriple samples : Int) +\n        (classCount isNGDTriple samples : Int) := by\n  rw [\n    global_minus_local_count_eq_delta_sum,\n    delta_sum_eq_pgd_count_minus_ngd_count\n  ]"),
    ("zero_requires_no_defects", "theorem zero_signed_delta_iff_ngd_pgd_counts_balance\n    (samples : List EvalTriple) :\n    deltaSum samples = 0 ↔\n      classCount isNGDTriple samples = classCount isPGDTriple samples := by\n  rw [delta_sum_eq_pgd_count_minus_ngd_count]\n  constructor <;> intro h <;> omega", "theorem zero_signed_delta_iff_ngd_pgd_counts_balance\n    (samples : List EvalTriple) :\n    deltaSum samples = 0 ↔\n      classCount isNGDTriple samples = 0 ∧ classCount isPGDTriple samples = 0 := by\n  rw [delta_sum_eq_pgd_count_minus_ngd_count]\n  constructor <;> intro h <;> omega"),
    ("pass_balance_inequality", "theorem global_count_eq_local_count_iff_ngd_pgd_counts_balance\n    (samples : List EvalTriple) :\n    globalPassCount samples = localPassCount samples ↔\n      classCount isNGDTriple samples = classCount isPGDTriple samples := by\n  have hbalance := global_minus_local_count_eq_pgd_minus_ngd samples\n  constructor\n  · intro h\n    have hzero :\n        (globalPassCount samples : Int) - (localPassCount samples : Int) = 0 := by\n      omega\n    rw [hbalance] at hzero\n    omega\n  · intro h\n    have hzero :\n        (classCount isPGDTriple samples : Int) -\n            (classCount isNGDTriple samples : Int) = 0 := by\n      omega\n    rw [← hbalance] at hzero\n    omega", "theorem global_count_eq_local_count_iff_ngd_pgd_counts_balance\n    (samples : List EvalTriple) :\n    globalPassCount samples ≠ localPassCount samples ↔\n      classCount isNGDTriple samples = classCount isPGDTriple samples := by\n  have hbalance := global_minus_local_count_eq_pgd_minus_ngd samples\n  constructor\n  · intro h\n    have hzero :\n        (globalPassCount samples : Int) - (localPassCount samples : Int) = 0 := by\n      omega\n    rw [hbalance] at hzero\n    omega\n  · intro h\n    have hzero :\n        (classCount isPGDTriple samples : Int) -\n            (classCount isNGDTriple samples : Int) = 0 := by\n      omega\n    rw [← hbalance] at hzero\n    omega"),
    ("root_sign", "theorem E8_signed_defect_balance (samples : List EvalTriple) :\n    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) :=\n  delta_sum_eq_pgd_count_minus_ngd_count samples", "theorem E8_signed_defect_balance (samples : List EvalTriple) :\n    deltaSum samples = (classCount isNGDTriple samples : Int) - (classCount isPGDTriple samples : Int) :=\n  delta_sum_eq_pgd_count_minus_ngd_count samples"),
];
#[test]
fn e8_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e8_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e8_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e8_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_signed_balance_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrISignedBalance.lean");
    for b in m["reused_source_blocks"].as_array().unwrap() {
        let text = b["text_lf"].as_str().unwrap();
        assert_eq!(
            sha256_hex(text.as_bytes()),
            b["sha256_lf"].as_str().unwrap()
        );
        assert!(norm(b["source_destination"].as_str().unwrap()).contains(text));
        assert!(target.contains(text));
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
    assert!(
        target.contains("EvaluatorGluingDefect.sumDelta_eq_pgd_minus_ngd (samples.map toOmega)")
    );
    assert!(
        target.contains("EvaluatorGluingDefect.sumDelta_zero_iff_balance (samples.map toOmega)")
    );
    assert!(target.contains("WitnessedDifference.LggrICountGap.E2_count_gap_eq_delta_sum samples"));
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9112/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 13);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
