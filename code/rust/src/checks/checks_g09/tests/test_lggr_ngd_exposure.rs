//! E11 source preservation, explicit proof adaptation, exposure bound and mutation custody.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrINgdExposure"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrINgdExposure.lean",
        "LggrE11Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("pointwise_and", "theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :\n    isLocalGreenTriple t = true ↔\n      isLocalAndGlobalGreenTriple t = true ∨ isNGDTriple t = true := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide", "theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :\n    isLocalGreenTriple t = true ↔\n      isLocalAndGlobalGreenTriple t = true ∧ isNGDTriple t = true := by\n  rcases t with ⟨e1, e2, eg⟩\n  cases e1 <;> cases e2 <;> cases eg <;> decide"),
    ("split_subtract", "theorem local_pass_count_eq_lgg_count_plus_ngd_count\n    (samples : List EvalTriple) :\n    localPassCount samples =\n      localAndGlobalGreenCount samples + classCount isNGDTriple samples := by\n  induction samples with\n  | nil => rfl\n  | cons x xs ih =>\n      have hx : (if isLocalGreenTriple x then 1 else 0) =\n          (if isLocalAndGlobalGreenTriple x then 1 else 0) +\n          (if isNGDTriple x then 1 else 0) := by\n        rcases x with ⟨a,b,c⟩\n        cases a <;> cases b <;> cases c <;> decide\n      change (if isLocalGreenTriple x then 1 else 0) + localPassCount xs =\n        ((if isLocalAndGlobalGreenTriple x then 1 else 0) + localAndGlobalGreenCount xs) +\n        ((if isNGDTriple x then 1 else 0) + classCount isNGDTriple xs)\n      omega", "theorem local_pass_count_eq_lgg_count_plus_ngd_count\n    (samples : List EvalTriple) :\n    localPassCount samples =\n      localAndGlobalGreenCount samples - classCount isNGDTriple samples := by\n  induction samples with\n  | nil => rfl\n  | cons x xs ih =>\n      have hx : (if isLocalGreenTriple x then 1 else 0) =\n          (if isLocalAndGlobalGreenTriple x then 1 else 0) +\n          (if isNGDTriple x then 1 else 0) := by\n        rcases x with ⟨a,b,c⟩\n        cases a <;> cases b <;> cases c <;> decide\n      change (if isLocalGreenTriple x then 1 else 0) + localPassCount xs =\n        ((if isLocalAndGlobalGreenTriple x then 1 else 0) + localAndGlobalGreenCount xs) +\n        ((if isNGDTriple x then 1 else 0) + classCount isNGDTriple xs)\n      omega"),
    ("strict_bound", "theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :\n    classCount isNGDTriple samples ≤ localPassCount samples := by\n  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples\n  omega", "theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :\n    classCount isNGDTriple samples < localPassCount samples := by\n  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples\n  omega"),
    ("zero_global_is_not_zero_ngd", "theorem local_pass_count_zero_implies_ngd_count_zero\n    (samples : List EvalTriple) :\n    localPassCount samples = 0 → classCount isNGDTriple samples = 0 := by\n  intro hzero\n  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples\n  omega", "theorem local_pass_count_zero_implies_ngd_count_zero\n    (samples : List EvalTriple) :\n    globalPassCount samples = 0 → classCount isNGDTriple samples = 0 := by\n  intro hzero\n  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples\n  omega"),
    ("positive_ngd_not_positive_global", "theorem ngd_count_positive_implies_local_pass_count_positive\n    (samples : List EvalTriple) :\n    0 < classCount isNGDTriple samples → 0 < localPassCount samples := by\n  intro hpos\n  have h := ngd_count_le_local_pass_count samples\n  omega", "theorem ngd_count_positive_implies_local_pass_count_positive\n    (samples : List EvalTriple) :\n    0 < classCount isNGDTriple samples → 0 < globalPassCount samples := by\n  intro hpos\n  have h := ngd_count_le_local_pass_count samples\n  omega"),
    ("root_reversed_bound", "theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :\n    classCount isNGDTriple samples ≤ localPassCount samples :=\n  ngd_count_le_local_pass_count samples", "theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :\n    classCount isNGDTriple samples ≥ localPassCount samples :=\n  ngd_count_le_local_pass_count samples"),
    ("omega_bound_not_equality", "theorem source_bound_from_omega (samples : List EvalTriple) :\n    classCount isNGDTriple samples ≤ localPassCount samples := by\n  rw [LggrICountGap.source_local_count,source_class_count _ _ _ source_ngd]\n  exact EvaluatorGluingDefect.ngd_le_local_passes (samples.map toOmega)", "theorem source_bound_from_omega (samples : List EvalTriple) :\n    classCount isNGDTriple samples = localPassCount samples := by\n  rw [LggrICountGap.source_local_count,source_class_count _ _ _ source_ngd]\n  exact EvaluatorGluingDefect.ngd_le_local_passes (samples.map toOmega)"),
    ("map_or", "theorem source_lgg (t : EvalTriple) :\n    isLocalAndGlobalGreenTriple t =\n      (EvaluatorGluingDefect.loc (toOmega t) && EvaluatorGluingDefect.gpass (toOmega t)) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl", "theorem source_lgg (t : EvalTriple) :\n    isLocalAndGlobalGreenTriple t =\n      (EvaluatorGluingDefect.loc (toOmega t) || EvaluatorGluingDefect.gpass (toOmega t)) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl"),
    ("count_map_or", "theorem source_lgg_count (samples : List EvalTriple) :\n    localAndGlobalGreenCount samples =\n      EvaluatorGluingDefect.cnt (fun t => EvaluatorGluingDefect.loc t && EvaluatorGluingDefect.gpass t)\n        (samples.map toOmega) :=\n  source_class_count samples _ _ source_lgg", "theorem source_lgg_count (samples : List EvalTriple) :\n    localAndGlobalGreenCount samples =\n      EvaluatorGluingDefect.cnt (fun t => EvaluatorGluingDefect.loc t || EvaluatorGluingDefect.gpass t)\n        (samples.map toOmega) :=\n  source_class_count samples _ _ source_lgg"),
    ("definition_or", "def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=\n  isLocalGreenTriple t && isGlobalGreenTriple t", "def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=\n  isLocalGreenTriple t || isGlobalGreenTriple t"),
    ("definition_global_count", "def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=\n  classCount isLocalAndGlobalGreenTriple samples", "def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=\n  classCount isGlobalGreenTriple samples"),
];
#[test]
fn e11_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e11_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e11_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e11_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_ngd_exposure_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrINgdExposure.lean");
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
    assert!(target.contains("EvaluatorGluingDefect.ngd_le_local_passes (samples.map toOmega)"));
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9115/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 9);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
