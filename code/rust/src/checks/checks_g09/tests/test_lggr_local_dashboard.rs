//! E3 retains the entire source fixture/proof block and all five root conjuncts.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrILocalDashboard"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrILocalDashboard.lean",
        "LggrE3Mutant.lean",
    )
};
const MUTATIONS:&[Mutation]=&[
 ("erase_green_global_pass","def singletonAllGreen : List EvalTriple :=\n  [{ e1 := true, e2 := true, eg := true }]","def singletonAllGreen : List EvalTriple :=\n  [{ e1 := true, e2 := true, eg := false }]"),
 ("erase_lggr_global_failure","def singletonLocalGreenGlobalRed : List EvalTriple :=\n  [{ e1 := true, e2 := true, eg := false }]","def singletonLocalGreenGlobalRed : List EvalTriple :=\n  [{ e1 := true, e2 := true, eg := true }]"),
 ("deny_local_collision","localPassCount singletonAllGreen =\n        localPassCount singletonLocalGreenGlobalRed","localPassCount singletonAllGreen ≠\n        localPassCount singletonLocalGreenGlobalRed"),
 ("erase_global_separation","globalPassCount singletonAllGreen ≠\n        globalPassCount singletonLocalGreenGlobalRed","globalPassCount singletonAllGreen =\n        globalPassCount singletonLocalGreenGlobalRed"),
 ("erase_ngd_separation","classCount isNGDTriple singletonAllGreen ≠\n        classCount isNGDTriple singletonLocalGreenGlobalRed","classCount isNGDTriple singletonAllGreen =\n        classCount isNGDTriple singletonLocalGreenGlobalRed"),
 ("erase_signed_separation","deltaSum singletonAllGreen ≠\n        deltaSum singletonLocalGreenGlobalRed","deltaSum singletonAllGreen =\n        deltaSum singletonLocalGreenGlobalRed"),
 ("wrong_omega_prefix_fixture","= EvaluatorGluingDefect.sampleA ∧","= EvaluatorGluingDefect.sampleB ∧"),
 ("deny_local_count_self_reader","¬ (∀ s : List EvalTriple, globalPassCount s = f (localPassCount s))","¬ (∀ s : List EvalTriple, localPassCount s = f (localPassCount s))"),
];
#[test]
fn e3_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e3_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e3_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e3_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_local_dashboard_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrILocalDashboard.lean");
    let old = &source[source.find("def singletonAllGreen").unwrap()
        ..source
            .find("theorem local_pass_count_does_not_determine_global_pass_count")
            .unwrap()];
    let active =
        &target[target.find("def singletonAllGreen").unwrap()..target.find("end Source").unwrap()];
    assert_eq!(old.trim(), active.trim());
    let root_source=norm("lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean");
    let source_e3 = &root_source[root_source
        .find("theorem E3_local_pass_count_does_not_determine_global")
        .unwrap()..root_source.find("/-- E4:").unwrap()];
    let target_e3 = &target[target
        .find("theorem E3_local_pass_count_does_not_determine_global")
        .unwrap()..target.find("theorem source_ngd_count").unwrap()];
    assert_eq!(source_e3.trim(), target_e3.trim());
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
    let old_root = &m["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old_root["path"].as_str().unwrap())).unwrap()),
        old_root["sha256"].as_str().unwrap()
    );
    assert!(target.contains("apply EvaluatorGluingDefect.dashboard_local_count_countermodel.2.2"));
    assert!(target.contains("source_class_count samples _ _ source_ngd"));
    assert!(target.contains("LggrICountGap.source_delta_sum,LggrICountGap.source_delta_sum] at h"));
    assert_eq!(m["lggr_deletion_eligible"], false);
}
