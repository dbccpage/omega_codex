//! E7 exact statement and source custody, including its explicit constructive proof replacement.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIDecomposition"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIDecomposition.lean",
        "LggrE7Mutant.lean",
    )
};
const MUTATIONS:&[Mutation]=&[
 ("pointwise_and_not_or","isEGDTriple t = true ↔ isNGDTriple t = true ∨ isPGDTriple t = true","isEGDTriple t = true ↔ isNGDTriple t = true ∧ isPGDTriple t = true"),
 ("source_split_omits_pgd","theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :\n    egdCount samples =\n      classCount isNGDTriple samples + classCount isPGDTriple samples :=\n  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).1","theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :\n    egdCount samples =\n      classCount isNGDTriple samples :=\n  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).1"),
 ("source_partition_wrong_length","theorem egd_zdr_count_partition (samples : List EvalTriple) :\n    egdCount samples + classCount isZDRTriple samples = samples.length :=\n  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).2","theorem egd_zdr_count_partition (samples : List EvalTriple) :\n    egdCount samples + classCount isZDRTriple samples = samples.length + 1 :=\n  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).2"),
 ("source_subtraction_as_addition","theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :\n    egdCount samples = samples.length - classCount isZDRTriple samples := by\n  have h := egd_zdr_count_partition samples\n  omega","theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :\n    egdCount samples = samples.length + classCount isZDRTriple samples := by\n  have h := egd_zdr_count_partition samples\n  omega"),
 ("root_omits_pgd","theorem E7_egd_decomposition (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧\n    egdCount samples + classCount isZDRTriple samples = samples.length :=\n  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩","theorem E7_egd_decomposition (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples ∧\n    egdCount samples + classCount isZDRTriple samples = samples.length :=\n  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩"),
 ("root_partition_counts_ngd","theorem E7_egd_decomposition (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧\n    egdCount samples + classCount isZDRTriple samples = samples.length :=\n  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩","theorem E7_egd_decomposition (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧\n    egdCount samples + classCount isNGDTriple samples = samples.length :=\n  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩"),
 ("omega_partition_counts_pgd","EvaluatorGluingDefect.egd samples + EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr samples = samples.length","EvaluatorGluingDefect.egd samples + EvaluatorGluingDefect.cnt EvaluatorGluingDefect.pgd samples = samples.length"),
 ("omega_source_split_omits_pgd","theorem source_decomposition_from_omega (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧","theorem source_decomposition_from_omega (samples : List EvalTriple) :\n    egdCount samples = classCount isNGDTriple samples ∧"),
 ("strict_count_bound","egdCount samples ≤ samples.length ∧","egdCount samples < samples.length ∧"),
 ("ngd_is_all_egd","classCount isNGDTriple samples ≤ egdCount samples ∧","classCount isNGDTriple samples = egdCount samples ∧"),
 ("empty_egd_one","egdCount [] = 0 ∧ classCount isNGDTriple [] = 0","egdCount [] = 1 ∧ classCount isNGDTriple [] = 0"),
 ("truncation_proves_partition","(0 : Nat) = 1 - 2 ∧ ¬ ((0 : Nat) + 2 = 1)","(0 : Nat) = 1 - 2 ∧ ((0 : Nat) + 2 = 1)"),
];
#[test]
fn e7_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e7_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e7_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e7_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_decomposition_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIDecomposition.lean");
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
    assert!(target.contains("EvaluatorGluingDefect.egd_eq_ngd_add_pgd (samples.map toOmega)"));
    assert!(target.contains("EvaluatorGluingDefect.defect_kinds_partition_length samples"));
    assert!(target.contains("EvaluatorGluingDefect.egd_eq_length_sub_zdr (samples.map toOmega)"));
    let audit = &m["archived_source_audit"];
    let full = audit["full_leaf_text_lf"].as_str().unwrap();
    assert_eq!(
        sha256_hex(full.as_bytes()),
        audit["full_leaf_sha256_lf"].as_str().unwrap()
    );
    assert!(norm(audit["source_destination"].as_str().unwrap()).contains(full));
    assert!(norm(audit["replay_source"].as_str().unwrap()).contains(full));
    let fixture = &m["comparison_fixture"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, fixture["path"].as_str().unwrap())).unwrap()),
        fixture["sha256_raw"].as_str().unwrap()
    );
    let receipt: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("dag/derivations/09_information/der_9111/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 11);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
