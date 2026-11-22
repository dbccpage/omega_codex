//! E18 exact failure partition, legacy guard and source-custody controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIGlobalFailure"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIGlobalFailure.lean",
        "LggrE18Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("total_not_offset", "theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :\n    samples.length = globalPassCount samples + globalFailureCount samples := by\n  induction samples with\n  | nil =>\n      rfl\n  | cons t ts ih =>\n      cases t with\n      | mk e1 e2 eg =>\n          cases eg <;>\n            simp [\n              globalPassCount,\n              globalFailureCount,\n              classCount,\n              isGlobalGreenTriple,\n              isGlobalFailureTriple,\n              ih\n            ] <;> omega", "theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :\n    samples.length + 1 = globalPassCount samples + globalFailureCount samples := by\n  induction samples with\n  | nil =>\n      rfl\n  | cons t ts ih =>\n      cases t with\n      | mk e1 e2 eg =>\n          cases eg <;>\n            simp [\n              globalPassCount,\n              globalFailureCount,\n              classCount,\n              isGlobalGreenTriple,\n              isGlobalFailureTriple,\n              ih\n            ] <;> omega"),
    ("indicator_partition", "theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :\n    (if isGlobalFailureTriple t then 1 else 0 : Nat) =\n      (if isNGDTriple t then 1 else 0) +\n      (if isLRGRTriple t then 1 else 0) := by\n  cases t with\n  | mk e1 e2 eg =>\n      cases e1 <;> cases e2 <;> cases eg <;>\n        decide", "theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :\n    (if isGlobalFailureTriple t then 1 else 0 : Nat) + 1 =\n      (if isNGDTriple t then 1 else 0) +\n      (if isLRGRTriple t then 1 else 0) := by\n  cases t with\n  | mk e1 e2 eg =>\n      cases e1 <;> cases e2 <;> cases eg <;>\n        decide"),
    ("global_failure_count_eq_ngd_add_lrgr", "theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :\n    globalFailureCount samples =\n      classCount isNGDTriple samples + lrgrCount samples := by\n  induction samples with\n  | nil =>\n      rfl\n  | cons t ts ih =>\n      change\n        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =\n          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +\n          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)\n      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]\n      omega", "theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :\n    globalFailureCount samples + 1 =\n      classCount isNGDTriple samples + lrgrCount samples := by\n  induction samples with\n  | nil =>\n      rfl\n  | cons t ts ih =>\n      change\n        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =\n          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +\n          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)\n      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]\n      omega"),
    ("E18_global_failure_decomposition", "theorem E18_global_failure_decomposition (samples : List EvalTriple) :\n    globalFailureCount samples =\n      classCount isNGDTriple samples + lrgrCount samples :=\n  global_failure_count_eq_ngd_add_lrgr samples", "theorem E18_global_failure_decomposition (samples : List EvalTriple) :\n    globalFailureCount samples + 1 =\n      classCount isNGDTriple samples + lrgrCount samples :=\n  global_failure_count_eq_ngd_add_lrgr samples"),
    ("source_partition_from_omega", "theorem source_partition_from_omega (samples : List EvalTriple) :\n    globalFailureCount samples = classCount isNGDTriple samples + lrgrCount samples := by\n  rw [source_failure_count,source_class_count _ _ _ source_ngd,source_lrgr_count]\n  exact EvaluatorGluingDefect.failures_eq_ngd_add_lrgr (samples.map toOmega)", "theorem source_partition_from_omega (samples : List EvalTriple) :\n    globalFailureCount samples + 1 = classCount isNGDTriple samples + lrgrCount samples := by\n  rw [source_failure_count,source_class_count _ _ _ source_ngd,source_lrgr_count]\n  exact EvaluatorGluingDefect.failures_eq_ngd_add_lrgr (samples.map toOmega)"),
    ("lrgr_adapter", "theorem source_lrgr (t : EvalTriple) :\n    isLRGRTriple t = EvaluatorGluingDefect.lrgr (toOmega t) := by\n  unfold isLRGRTriple EvaluatorGluingDefect.lrgr\n  rw [LggrICountGap.source_local]\n  rfl", "theorem source_lrgr (t : EvalTriple) :\n    isLRGRTriple t = !EvaluatorGluingDefect.lrgr (toOmega t) := by\n  unfold isLRGRTriple EvaluatorGluingDefect.lrgr\n  rw [LggrICountGap.source_local]\n  rfl"),
    ("failure_adapter", "theorem source_failure (t : EvalTriple) :\n    isGlobalFailureTriple t = EvaluatorGluingDefect.gfail (toOmega t) := rfl", "theorem source_failure (t : EvalTriple) :\n    isGlobalFailureTriple t = !EvaluatorGluingDefect.gfail (toOmega t) := rfl"),
    ("lrgr_count", "theorem source_lrgr_count (samples : List EvalTriple) :\n    lrgrCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.lrgr (samples.map toOmega) :=\n  source_class_count samples _ _ source_lrgr", "theorem source_lrgr_count (samples : List EvalTriple) :\n    lrgrCount samples + 1 = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.lrgr (samples.map toOmega) :=\n  source_class_count samples _ _ source_lrgr"),
    ("failure_count", "theorem source_failure_count (samples : List EvalTriple) :\n    globalFailureCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gfail (samples.map toOmega) :=\n  source_class_count samples _ _ source_failure", "theorem source_failure_count (samples : List EvalTriple) :\n    globalFailureCount samples + 1 = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gfail (samples.map toOmega) :=\n  source_class_count samples _ _ source_failure"),
    ("pointwise_union", "theorem failure_iff_ngd_or_lrgr (t : EvalTriple) :\n    isGlobalFailureTriple t = true ↔ isNGDTriple t = true ∨ isLRGRTriple t = true := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> decide", "theorem failure_iff_ngd_or_lrgr (t : EvalTriple) :\n    isGlobalFailureTriple t = true ↔ isNGDTriple t = true ∧ isLRGRTriple t = true := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> decide"),
    ("disjointness", "theorem failure_classes_disjoint (t : EvalTriple) :\n    ¬ (isNGDTriple t = true ∧ isLRGRTriple t = true) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> decide", "theorem failure_classes_disjoint (t : EvalTriple) :\n    (isNGDTriple t = true ∧ isLRGRTriple t = true) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> decide"),
    ("strict_gap_needs_lrgr", "theorem source_strict_gap (samples : List EvalTriple) :\n    classCount isNGDTriple samples < globalFailureCount samples ↔\n      ∃ t, t ∈ samples ∧ isLRGRTriple t = true := by\n  rw [source_class_count _ _ _ source_ngd,source_failure_count]\n  rw [EvaluatorGluingDefect.ngd_lt_failures_iff_lrgr]\n  constructor\n  · rintro ⟨t,ht,h⟩\n    obtain ⟨s,hs,eq⟩ := List.mem_map.mp ht\n    subst t\n    exact ⟨s,hs,(source_lrgr s).trans h⟩\n  · rintro ⟨t,ht,h⟩\n    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_lrgr t).symm.trans h⟩", "theorem source_strict_gap (samples : List EvalTriple) :\n    classCount isNGDTriple samples < globalFailureCount samples ↔\n      ∃ t, t ∈ samples ∧ isNGDTriple t = true := by\n  rw [source_class_count _ _ _ source_ngd,source_failure_count]\n  rw [EvaluatorGluingDefect.ngd_lt_failures_iff_lrgr]\n  constructor\n  · rintro ⟨t,ht,h⟩\n    obtain ⟨s,hs,eq⟩ := List.mem_map.mp ht\n    subst t\n    exact ⟨s,hs,(source_lrgr s).trans h⟩\n  · rintro ⟨t,ht,h⟩\n    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_lrgr t).symm.trans h⟩"),
    ("both_witness_guard", "theorem source_guarded_strict_gap (samples : List EvalTriple)\n    (hBoth : (∃ t, t ∈ samples ∧ isNGDTriple t = true) ∧\n      (∃ t, t ∈ samples ∧ isLRGRTriple t = true)) :\n    0 < classCount isNGDTriple samples ∧\n      classCount isNGDTriple samples < globalFailureCount samples := by\n  constructor\n  · rw [source_class_count _ _ _ source_ngd,EvaluatorGluingDefect.cnt_pos_iff]\n    obtain ⟨t,ht,h⟩ := hBoth.1\n    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_ngd t).symm.trans h⟩\n  · exact (source_strict_gap samples).mpr hBoth.2", "theorem source_guarded_strict_gap (samples : List EvalTriple)\n    (hBoth : (∃ t, t ∈ samples ∧ isNGDTriple t = true) ∧\n      (∃ t, t ∈ samples ∧ isNGDTriple t = true)) :\n    0 < classCount isNGDTriple samples ∧\n      classCount isNGDTriple samples < globalFailureCount samples := by\n  constructor\n  · rw [source_class_count _ _ _ source_ngd,EvaluatorGluingDefect.cnt_pos_iff]\n    obtain ⟨t,ht,h⟩ := hBoth.1\n    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_ngd t).symm.trans h⟩\n  · exact (source_strict_gap samples).mpr hBoth.2"),
    ("empty_counts_zero", "theorem empty_counts :\n    globalFailureCount [] = 0 ∧ classCount isNGDTriple [] = 0 ∧ lrgrCount [] = 0 :=\n  ⟨rfl,rfl,rfl⟩", "theorem empty_counts :\n    globalFailureCount [] = 1 ∧ classCount isNGDTriple [] = 0 ∧ lrgrCount [] = 0 :=\n  ⟨rfl,rfl,rfl⟩"),
    ("global_failure_definition", "def isGlobalFailureTriple (t : EvalTriple) : Bool :=\n  !t.eg", "def isGlobalFailureTriple (t : EvalTriple) : Bool :=\n  t.eg"),
    ("lrgr_disjoint_definition", "(!isLocalGreenTriple t) && (!t.eg)", "isLocalGreenTriple t && (!t.eg)"),
];
#[test]
fn e18_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e18_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e18_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e18_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_global_failure_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIGlobalFailure.lean");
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
        "EvaluatorGluingDefect.failures_eq_ngd_add_lrgr",
        "EvaluatorGluingDefect.ngd_lt_failures_iff_lrgr",
        "EvaluatorGluingDefect.cnt_pos_iff",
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
    let full = audit["source_slice_text_lf"].as_str().unwrap();
    assert_eq!(
        sha256_hex(full.as_bytes()),
        audit["source_slice_sha256_lf"].as_str().unwrap()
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9122/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 14);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
