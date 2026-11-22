//! E6 exact statement and source custody, including its explicit constructive proof replacement.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIZeroGate"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIZeroGate.lean",
        "LggrE6Mutant.lean",
    )
};
const MUTATIONS:&[Mutation]=&[
 ("egd_or_changed_to_and","  isNGDTriple t || isPGDTriple t","  isNGDTriple t && isPGDTriple t"),
 ("egd_counts_zdr","  classCount isEGDTriple samples","  classCount isZDRTriple samples"),
 ("false_iff_wrong_zdr","isEGDTriple t = false ↔ isZDRTriple t = true","isEGDTriple t = false ↔ isZDRTriple t = false"),
 ("true_iff_wrong_zdr","isEGDTriple t = true ↔ isZDRTriple t = false","isEGDTriple t = true ↔ isZDRTriple t = true"),
 ("source_zero_means_one","theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :\n    egdCount samples = 0 ↔ allZDR samples","theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :\n    egdCount samples = 1 ↔ allZDR samples"),
 ("root_zero_means_one","theorem E6_egd_zero_iff_all_zdr (samples : List EvalTriple) :\n    egdCount samples = 0 ↔ allZDR samples :=\n  egd_count_zero_iff_all_zdr samples","theorem E6_egd_zero_iff_all_zdr (samples : List EvalTriple) :\n    egdCount samples = 1 ↔ allZDR samples :=\n  egd_count_zero_iff_all_zdr samples"),
 ("membership_transport_negated","allZDR samples ↔ ∀ t, t ∈ samples.map toOmega","¬ allZDR samples ↔ ∀ t, t ∈ samples.map toOmega"),
 ("omega_zero_means_one","theorem source_zero_gate_from_omega (samples : List EvalTriple) :\n    egdCount samples = 0 ↔ allZDR samples","theorem source_zero_gate_from_omega (samples : List EvalTriple) :\n    egdCount samples = 1 ↔ allZDR samples"),
 ("bool_quantifier_negated","samples.all isZDRTriple = true ↔ allZDR samples","samples.all isZDRTriple = false ↔ allZDR samples"),
 ("empty_not_vacuous","egdCount [] = 0 ∧ allZDR []","egdCount [] = 0 ∧ ¬ allZDR []"),
 ("cancellation_count_zero","egdCount cancellationSamples = 2 ∧","egdCount cancellationSamples = 0 ∧"),
 ("exists_instead_of_forall","  ∀ t, t ∈ samples → isZDRTriple t = true","  ∃ t, t ∈ samples ∧ isZDRTriple t = true"),
];
#[test]
fn e6_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e6_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e6_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e6_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_zero_gate_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIZeroGate.lean");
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
    assert!(target.contains("EvaluatorGluingDefect.egd_zero_iff_all_zdr (samples.map toOmega)"));
    assert!(target.contains("source_class_count samples _ _ source_nonzero"));
    assert!(target.contains("rw [source_zdr t]"));
    let receipt: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("dag/derivations/09_information/der_9110/evidence/lean.json"))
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
