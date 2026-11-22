//! D3: published residual proof custody and real Lean negative controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIFullResidual"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIFullResidual.lean",
        "LggrD3Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("reverse_weight_defect", "wg - wr * wl", "wr * wl - wg"),
    ("replace_weight_product", "wg - wr * wl", "wg - wr - wl"),
    ("erase_cross_term", "deltaEval p * deltaWeight p\n", "0\n"),
    (
        "reverse_cross_term",
        "deltaEval p * deltaWeight p\n",
        "-(deltaEval p * deltaWeight p)\n",
    ),
    (
        "drop_carrier_inverse",
        "C.add wg (neg product)",
        "C.add wg product",
    ),
    (
        "wrong_cross_total",
        "crossResidual = -2 := by decide",
        "crossResidual = -1 := by decide",
    ),
    (
        "erase_cross_requirement",
        "globalTotal ≠ localTotal + evalResidual + weightResidual := by decide",
        "globalTotal = localTotal + evalResidual + weightResidual := by decide",
    ),
];
#[test]
fn d3_mutation_anchors() {
    H.assert_table_well_formed(MUTATIONS);
}
#[test]
fn d3_original_compiles() {
    H.assert_original_compiles();
}
#[test]
fn d3_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS);
}
#[test]
fn d3_source_proof_reuse_and_custody() {
    let root = repo_root();
    let evidence = root.join("dag/derivations/09_information/der_9103/evidence");
    let m: serde_json::Value =
        serde_json::from_slice(&std::fs::read(evidence.join("source_custody.json")).unwrap())
            .unwrap();
    assert_eq!(
        m["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    for p in m["preserved_files"].as_array().unwrap() {
        let b = std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap();
        assert_eq!(sha256_hex(&b), p["sha256"].as_str().unwrap());
    }
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    let parts: Vec<String> = m["source_sections"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            let text = norm(s["source"].as_str().unwrap());
            let start = s["start"].as_str().unwrap();
            let end = s["end"].as_str().unwrap();
            text[text.find(start).unwrap()..text.find(end).unwrap()]
                .trim()
                .to_string()
        })
        .collect();
    let target = norm("lean4/WitnessedDifference/LggrIFullResidual.lean");
    let start = target.find("open LggrIEvaluatorResidual.Source\n").unwrap()
        + "open LggrIEvaluatorResidual.Source\n".len();
    let end = target.find("\nend Source").unwrap();
    assert_eq!(parts.join("\n\n"), target[start..end].trim());
    for p in m["checked_inputs"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
            p["sha256_lf"].as_str().unwrap()
        );
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
