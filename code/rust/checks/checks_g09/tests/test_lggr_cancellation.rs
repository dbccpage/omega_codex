//! D4 exact source correspondence, existing-proof reuse and negative controls.
#[path = "support/lggr_custody.rs"]
mod lggr_custody;
use lggr_custody::input_path as recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrICancellation"),
    ..Harness::new(
        "fm/lean/ProofChecks/WitnessedDifference/LggrICancellation.lean",
        "LggrD4Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "reverse_source_defect",
        "= EvaluatorGluingDefect.delta ⟨e1,e2,eg⟩",
        "= -EvaluatorGluingDefect.delta ⟨e1,e2,eg⟩",
    ),
    (
        "erase_negative_trace",
        "deltaEval true true false",
        "deltaEval true true true",
    ),
    (
        "erase_positive_trace",
        "deltaEval false false true",
        "deltaEval false false false",
    ),
    (
        "wrong_net_total",
        "cancellationDeltaNeg + cancellationDeltaPos = 0 ∧",
        "cancellationDeltaNeg + cancellationDeltaPos = 1 ∧",
    ),
    (
        "zero_pointwise_negative",
        "(cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0)",
        "(cancellationDeltaNeg = 0 ∧ cancellationDeltaPos ≠ 0)",
    ),
    (
        "erase_retained_defects",
        "EvaluatorGluingDefect.egd EvaluatorGluingDefect.cancelSample = 2",
        "EvaluatorGluingDefect.egd EvaluatorGluingDefect.cancelSample = 0",
    ),
];
#[test]
fn d4_anchors() {
    H.assert_table_well_formed(MUTATIONS);
}
#[test]
fn d4_original_compiles() {
    H.assert_original_compiles();
}
#[test]
fn d4_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS);
}
#[test]
fn d4_source_correspondence_and_custody() {
    let root = repo_root();
    let evidence = root.join("dag/derivations/09_information/der_9104/evidence");
    let m: serde_json::Value =
        serde_json::from_slice(&std::fs::read(root.join("anomalon/omega_engine_operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_cancellation_source_custody.json")).unwrap())
            .unwrap();
    assert_eq!(
        m["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    for p in m["preserved_files"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap()),
            p["sha256"].as_str().unwrap()
        );
    }
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    let source = norm(m["definition_source"].as_str().unwrap());
    let target = norm("fm/lean/ProofChecks/WitnessedDifference/LggrICancellation.lean");
    let published = source[source.find("def cancellationDeltaNeg").unwrap()
        ..source.find("theorem cancellation_negative_delta").unwrap()]
        .trim();
    let active = target
        [target.find("def cancellationDeltaNeg").unwrap()..target.find("end Source").unwrap()]
        .trim();
    assert_eq!(published, active);
    let source_root = norm(m["published_root_copy"].as_str().unwrap());
    let name = "theorem D4_cancellation_not_pointwise_zero";
    let statement = |s: &str| {
        let tail = &s[s.find(name).unwrap()..];
        tail[..tail.find(":=").unwrap()]
            .split_whitespace()
            .collect::<String>()
    };
    assert_eq!(statement(&source_root), statement(&target));
    assert!(target.contains("have h := EvaluatorGluingDefect.cancellation_countermodel"));
    for p in m["checked_inputs"].as_array().unwrap() {
        lggr_custody::check_text(&root, p);
    }
    let old = &m["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old["path"].as_str().unwrap())).unwrap()),
        old["sha256"].as_str().unwrap()
    );
    assert_eq!(m["lggr_deletion_eligible"], false);
}
