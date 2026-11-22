//! E2 source correspondence, integer-sign boundary and actual Lean mutations.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrICountGap"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrICountGap.lean",
        "LggrE2Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "local_or_not_and",
        "localProduct t.e1 t.e2 == 1",
        "t.e1 || t.e2",
    ),
    (
        "global_complement",
        "def isGlobalGreenTriple (t : EvalTriple) : Bool :=\n  t.eg",
        "def isGlobalGreenTriple (t : EvalTriple) : Bool :=\n  !t.eg",
    ),
    (
        "local_counter_uses_global",
        "classCount isLocalGreenTriple samples",
        "classCount isGlobalGreenTriple samples",
    ),
    (
        "global_counter_uses_local",
        "classCount isGlobalGreenTriple samples",
        "classCount isLocalGreenTriple samples",
    ),
    (
        "reverse_signed_defect",
        "(samples.map fun t => deltaEval t.e1 t.e2 t.eg).sum",
        "(samples.map fun t => -deltaEval t.e1 t.e2 t.eg).sum",
    ),
    (
        "drop_first_occurrence",
        "(samples.map fun t => deltaEval t.e1 t.e2 t.eg).sum",
        "(samples.tail.map fun t => deltaEval t.e1 t.e2 t.eg).sum",
    ),
    (
        "add_counts_in_conclusion",
        "(globalPassCount samples : Int) - (localPassCount samples : Int) = deltaSum samples",
        "(globalPassCount samples : Int) + (localPassCount samples : Int) = deltaSum samples",
    ),
    (
        "erase_negative_boundary",
        "deltaSum twoLocalGreenGlobalRed = -2",
        "deltaSum twoLocalGreenGlobalRed = 0",
    ),
];
#[test]
fn e2_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e2_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e2_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e2_exact_source_correspondence_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_count_gap_source_custody.json"),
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
    let source=norm("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/07_dashboard_insufficiency.lean");
    let copied = &source[source.find("def isLocalGreenTriple").unwrap()
        ..source.find("def singletonAllGreen").unwrap()];
    let target = norm("lean4/WitnessedDifference/LggrICountGap.lean");
    let active =
        &target[target.find("def isLocalGreenTriple").unwrap()..target.find("end Source").unwrap()];
    assert_eq!(copied.trim(), active.trim());
    let source_root=norm("lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean");
    let statement = |s: &str| {
        let tail = &s[s.find("theorem E2_count_gap_eq_delta_sum").unwrap()..];
        tail[..tail.find(":=").unwrap()]
            .split_whitespace()
            .collect::<String>()
    };
    assert_eq!(statement(&source_root), statement(&target));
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
    assert!(target.contains(
        "exact EvaluatorGluingDefect.global_minus_local_eq_sumDelta (samples.map toOmega)"
    ));
    assert!(target.contains("source_class_count samples _ _ source_local"));
    assert!(target.contains("source_class_count samples _ _ source_global"));
    assert_eq!(m["lggr_deletion_eligible"], false);
}
