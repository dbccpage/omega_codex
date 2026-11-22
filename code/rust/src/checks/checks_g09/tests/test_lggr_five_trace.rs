//! DER-364 source custody and real Lean statement-mutation checks.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};

const HARNESS: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIFiveTrace"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIFiveTrace.lean",
        "LggrFiveTraceMutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "wrong_local_count",
        "(cnt loc fixture : Int) = 3 :=",
        "(cnt loc fixture : Int) = 2 :=",
    ),
    (
        "wrong_global_count",
        "(cnt gpass fixture : Int) = 1 :=",
        "(cnt gpass fixture : Int) = 2 :=",
    ),
    (
        "reversed_defect_sign",
        "sumDelta fixture = -2 :=",
        "sumDelta fixture = 2 :=",
    ),
    (
        "wrong_ngd_count",
        "cnt ngd fixture = 2 :=",
        "cnt ngd fixture = 4 :=",
    ),
    ("wrong_denominator", "den := fixture.length", "den := 4"),
    (
        "drop_duplicate",
        "⟨true, true, false⟩, ⟨true, true, false⟩,",
        "⟨true, true, false⟩,",
    ),
    (
        "change_row_four",
        "⟨true, false, false⟩, ⟨false, true, false⟩]",
        "⟨true, true, false⟩, ⟨false, true, false⟩]",
    ),
];
#[test]
fn b2_mutation_anchors() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}
#[test]
fn b2_original_compiles() {
    HARNESS.assert_original_compiles();
}
#[test]
fn b2_false_statements_fail() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}

#[test]
fn b2_source_custody_and_proof_dependencies() {
    let root = repo_root();
    let manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("dag/derivations/09_information/der_364/evidence/source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    for entry in manifest["preserved_files"].as_array().unwrap() {
        let bytes = std::fs::read(recorded_path(&root, entry["destination"].as_str().unwrap())).unwrap();
        assert_eq!(sha256_hex(&bytes), entry["sha256"].as_str().unwrap());
    }
    for entry in manifest["preserved_passages"].as_array().unwrap() {
        let text =
            std::fs::read_to_string(recorded_path(&root, entry["destination"].as_str().unwrap())).unwrap();
        let start = entry["destination_start_line"].as_u64().unwrap() as usize;
        let end = entry["destination_end_line"].as_u64().unwrap() as usize;
        let excerpt = text
            .lines()
            .skip(start - 1)
            .take(end - start + 1)
            .collect::<Vec<_>>()
            .join("\n");
        assert_eq!(
            sha256_hex(excerpt.as_bytes()),
            entry["sha256_lf"].as_str().unwrap()
        );
    }
    for entry in manifest["checked_inputs"].as_array().unwrap() {
        let bytes = std::fs::read(recorded_path(&root, entry["path"].as_str().unwrap())).unwrap();
        let normalized = String::from_utf8(bytes).unwrap().replace("\r\n", "\n");
        assert_eq!(
            sha256_hex(normalized.as_bytes()),
            entry["sha256_lf"].as_str().unwrap()
        );
    }
    for name in ["source", "adapter"] {
        let receipt: serde_json::Value = serde_json::from_slice(
            &std::fs::read(root.join(format!(
                "dag/derivations/09_information/der_364/evidence/lean_{name}.json"
            )))
            .unwrap(),
        )
        .unwrap();
        assert_eq!(receipt["verified"], true);
        assert!(receipt["dependencies"]
            .as_object()
            .unwrap()
            .values()
            .all(|a| a.as_array().unwrap().is_empty()));
    }
    assert_eq!(manifest["lggr_deletion_eligible"], false);
}
