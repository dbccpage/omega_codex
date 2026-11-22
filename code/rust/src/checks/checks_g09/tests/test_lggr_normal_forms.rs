//! Exact E5 source reuse and complete arithmetic/Boolean equivalences.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrINormalForms"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrINormalForms.lean",
        "LggrE5Mutant.lean",
    )
};
const MUTATIONS:&[Mutation]=&[
 ("ngd_requires_red_local","theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :\n    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0","theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :\n    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 0"),
 ("ngd_requires_green_global","theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :\n    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0","theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :\n    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 1"),
 ("pgd_requires_green_local","theorem pgd_iff_local_red_global_green (e1 e2 eg : Bool) :\n    isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1","theorem pgd_iff_local_red_global_green (e1 e2 eg : Bool) :\n    isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 1"),
 ("zdr_means_disagreement","theorem zdr_iff_global_equals_local_product (e1 e2 eg : Bool) :\n    isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2","theorem zdr_iff_global_equals_local_product (e1 e2 eg : Bool) :\n    isZDR e1 e2 eg = true ↔ b2i eg ≠ localProduct e1 e2"),
 ("inverse_confuses_pgd","localProduct e1 e2 = 1 ∧ b2i eg = 0 ↔ isNGD e1 e2 eg = true","localProduct e1 e2 = 1 ∧ b2i eg = 0 ↔ isPGD e1 e2 eg = true"),
 ("root_pgd_wrong_global","theorem E5_defect_class_semantic_normal_forms (e1 e2 eg : Bool) :\n    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧\n    (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧\n    (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) :=\n  defect_class_semantic_normal_forms e1 e2 eg","theorem E5_defect_class_semantic_normal_forms (e1 e2 eg : Bool) :\n    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧\n    (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 0) ∧\n    (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) :=\n  defect_class_semantic_normal_forms e1 e2 eg"),
 ("omega_ngd_wrong_global","(EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.loc t = true ∧ EvaluatorGluingDefect.gpass t = false)","(EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.loc t = true ∧ EvaluatorGluingDefect.gpass t = true)"),
 ("omega_ngd_wrong_sign","(EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.delta t = -1)","(EvaluatorGluingDefect.ngd t = true ↔ EvaluatorGluingDefect.delta t = 1)"),
];
#[test]
fn e5_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e5_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e5_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e5_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_normal_forms_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrINormalForms.lean");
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
    assert!(target.contains("EvaluatorGluingDefect.exactly_one_defect_class t"));
    assert!(target.contains("(EvaluatorGluingDefect.delta_eq_zero_iff_zdr t).symm"));
    assert!(target.contains("rw [source_ngd t]"));
    assert!(target.contains("rw [source_pgd t]"));
    assert!(target.contains("rw [source_zdr t]"));
    assert_eq!(m["lggr_deletion_eligible"], false);
}
