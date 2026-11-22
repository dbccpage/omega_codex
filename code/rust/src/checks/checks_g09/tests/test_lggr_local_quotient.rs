//! Exact E4 source reuse, quotient correspondence and semantic mutants.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrILocalQuotient"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrILocalQuotient.lean",
        "LggrE4Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "erase_green_global",
        "def allGreenTriple : EvalTriple :=\n  { e1 := true, e2 := true, eg := true }",
        "def allGreenTriple : EvalTriple :=\n  { e1 := true, e2 := true, eg := false }",
    ),
    (
        "erase_red_global",
        "def lggrTriple : EvalTriple :=\n  { e1 := true, e2 := true, eg := false }",
        "def lggrTriple : EvalTriple :=\n  { e1 := true, e2 := true, eg := true }",
    ),
    (
        "source_global_key",
        "def sameLocalGreenDiff (x y : EvalTriple) : Bool :=\n  isLocalGreenTriple x == isLocalGreenTriple y",
        "def sameLocalGreenDiff (x y : EvalTriple) : Bool :=\n  isGlobalGreenTriple x == isGlobalGreenTriple y",
    ),
    (
        "target_global_key",
        "r := fun x y => EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y",
        "r := fun x y => EvaluatorGluingDefect.gpass x = EvaluatorGluingDefect.gpass y",
    ),
    (
        "lossy_carrier_map",
        "def fromOmega (t : EvaluatorGluingDefect.EvalTriple) : EvalTriple := ⟨t.e1,t.e2,t.eg⟩",
        "def fromOmega (t : EvaluatorGluingDefect.EvalTriple) : EvalTriple := ⟨t.e1,t.e2,!t.eg⟩",
    ),
    (
        "deny_source_roundtrip",
        "fromOmegaQuotient (toOmegaQuotient q) = q",
        "fromOmegaQuotient (toOmegaQuotient q) ≠ q",
    ),
    (
        "deny_local_descent",
        "¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.gpass",
        "¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.loc",
    ),
    (
        "deny_constant_descent",
        "¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.delta",
        "¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid (fun _ => (0 : Int))",
    ),
    (
        "erase_true_class",
        "Quotient.mk omegaLocalSetoid ⟨b,true,false⟩",
        "Quotient.mk omegaLocalSetoid ⟨b,false,false⟩",
    ),
];
#[test]
fn e4_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e4_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e4_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e4_exact_proof_reuse_and_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_local_quotient_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrILocalQuotient.lean");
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
    assert!(target.contains("OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness _ _ omega_exact_witness.1 omega_exact_witness.2.1"));
    assert!(target.contains("OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness _ _ omega_exact_witness.1 omega_exact_witness.2.2"));
    assert!(target.contains("LggrICountGap.source_local"));
    assert!(target.contains("LggrICountGap.source_delta t"));
    assert_eq!(m["lggr_deletion_eligible"], false);
}
