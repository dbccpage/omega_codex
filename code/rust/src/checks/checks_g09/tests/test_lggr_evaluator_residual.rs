//! D2: published residual proof custody and real Lean negative controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIEvaluatorResidual"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIEvaluatorResidual.lean",
        "LggrD2Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "reverse_defect",
        "bit eg - bit (er && el)",
        "bit (er && el) - bit eg",
    ),
    (
        "false_weight_factorization",
        "(g2 : ∀ b r l, wg (g1.concat (b := b) r l) = wr b r * wl b l)",
        "(g2 : ∀ b r l, wg (g1.concat (b := b) r l) = wr b r + wl b l)",
    ),
    (
        "ngd_wrong_sign",
        "else (if localPass then neg w else C.zero)",
        "else (if localPass then w else C.zero)",
    ),
    (
        "erase_pgd",
        "if eg then (if localPass then C.zero else w)",
        "if eg then (if localPass then C.zero else C.zero)",
    ),
    (
        "drop_inverse_law",
        "(cancel : ∀ w, C.add w (neg w) = C.zero) (eg localPass : Bool)",
        "(cancel : True) (eg localPass : Bool)",
    ),
    ("wrong_residual_total", "= -10 := by", "= -9 := by"),
    (
        "erase_cancelled_defects",
        "defect false true true = -1 ∧ defect true false false = 1 := by decide",
        "defect false true true = 0 ∧ defect true false false = 0 := by decide",
    ),
];
#[test]
fn d2_mutation_anchors() {
    H.assert_table_well_formed(MUTATIONS);
}
#[test]
fn d2_original_compiles() {
    H.assert_original_compiles();
}
#[test]
fn d2_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS);
}
#[test]
fn d2_source_proof_reuse_and_custody() {
    let root = repo_root();
    let evidence = root.join("dag/derivations/09_information/der_9102/evidence");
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
    let target = norm("lean4/WitnessedDifference/LggrIEvaluatorResidual.lean");
    let start = target.find("namespace Source\n").unwrap() + "namespace Source\n".len();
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
