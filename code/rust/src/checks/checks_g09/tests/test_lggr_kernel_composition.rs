//! C1: real Lean mutations and exact source-definition reuse.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIKernelComposition"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIKernelComposition.lean",
        "LggrC1Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("drop_nodup", "nodup : items.Nodup", "nodup : True"),
    (
        "drop_completeness",
        "complete : ∀ x, x ∈ items",
        "complete : ∀ (_x : X), True",
    ),
    (
        "replace_g2",
        "wg (g1.concat (b := b) r l) = C.mul (wr b r) (wl b l)",
        "wg (g1.concat (b := b) r l) = C.zero",
    ),
    (
        "replace_g3_and_with_or",
        "eg (g1.concat (b := b) r l) = (er b r && el b l)",
        "eg (g1.concat (b := b) r l) = (er b r || el b l)",
    ),
    (
        "change_boolean_mask",
        "if e then w else C.zero",
        "if e then C.zero else w",
    ),
    (
        "duplicate_global_path",
        "Sum.inr false, Sum.inl (false,false), Sum.inl (true,true)]",
        "Sum.inr false, Sum.inl (false,false), Sum.inl (false,false)]",
    ),
    (
        "wrong_total",
        "sum intAmps global.items wg = 63 := rfl",
        "sum intAmps global.items wg = 62 := rfl",
    ),
];
#[test]
fn c1_mutation_anchors() {
    H.assert_table_well_formed(MUTATIONS);
}
#[test]
fn c1_original_compiles() {
    H.assert_original_compiles();
}
#[test]
fn c1_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS);
}
#[test]
fn c1_source_reuse_and_custody() {
    let root = repo_root();
    let evidence = root.join("dag/derivations/09_information/der_9101/evidence");
    let m: serde_json::Value =
        serde_json::from_slice(&std::fs::read(evidence.join("source_custody.json")).unwrap())
            .unwrap();
    for p in m["preserved_files"].as_array().unwrap() {
        let bytes = std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap();
        assert_eq!(sha256_hex(&bytes), p["sha256"].as_str().unwrap());
    }
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    let r = &m["source_reuse"];
    let s = norm(r["source"].as_str().unwrap());
    let t = norm(r["target"].as_str().unwrap());
    let start = r["start_marker"].as_str().unwrap();
    let end = r["end_marker"].as_str().unwrap();
    let source = s[s.find(start).unwrap()..s.find(end).unwrap()]
        .to_string()
        .replace("infixl:25 \" ≃ \" => Equiv\n", "")
        .replace(
            "Path a c ≃ ((b : Boundary) × (Path (toState b) c × Path a (toState b))) where",
            "Equiv (Path a c) ((b : Boundary) × (Path (toState b) c × Path a (toState b))) where",
        );
    let target =
        &t[t.find(start).unwrap()..t.find(r["active_end_marker"].as_str().unwrap()).unwrap()];
    assert_eq!(source.trim(), target.trim());
    for p in m["checked_inputs"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
            p["sha256_lf"].as_str().unwrap()
        );
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
