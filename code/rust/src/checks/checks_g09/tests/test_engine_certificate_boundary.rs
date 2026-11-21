//! DER-15051: real Lean/Rust certificate comparison and semantic mutations.
use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use omega_codex_kernels::spine::information::engine_obstruction_gate::{
    decide_table, verify_factor_witness, verify_min_residue_witness, AuthorityEffect,
    FactorWitness, TableDecision, MAX_RECORDS,
};

const HARNESS: Harness = Harness::new(
    "lean4/WitnessedDifference/EngineCertificateBoundary.lean",
    "EngineCertificateBoundaryMutant.lean",
);

const MUTATIONS: &[Mutation] = &[
    (
        "factor_input_cap_removed",
        "decide (n ≤ cap ∧ rows.length ≤ cap ∧ RowsValid q a rows)",
        "decide (True ∧ rows.length ≤ cap ∧ RowsValid q a rows)",
    ),
    (
        "factor_duplicate_keys_allowed",
        "  (rows.map Prod.fst).Nodup ∧",
        "  True ∧",
    ),
    (
        "residue_input_cap_removed",
        "decide (n ≤ cap ∧ ResidueValid q a i j)",
        "decide (True ∧ ResidueValid q a i j)",
    ),
];

#[test]
fn mutation_anchors_are_current() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_campaign_paths_and_open_obligations_remain_registered() {
    use sha2::{Digest, Sha256};
    let root = codex_check_common::repo_root();
    let read = |path: &str| -> serde_json::Value {
        serde_json::from_str(&std::fs::read_to_string(root.join(path)).unwrap()).unwrap()
    };
    let manifest = read("dag/derivations/08_spine/hypothesis_h_review/evidence/campaign_manifest.json");
    let source = std::fs::read(
        root.join("dag/derivations/08_spine/hypothesis_h_review/gemini_inventory_original.md"),
    )
    .unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(source)),
        manifest["source_sha256"].as_str().unwrap()
    );
    let dag = read("dag/derivation_dag.json");
    let nodes = dag["nodes"].as_array().unwrap();
    let original = manifest["original_nodes"].as_array().unwrap();
    assert_eq!(original.len(), 18);
    let expected = [
        15000, 15001, 15002, 15009, 15010, 15011, 15012, 15020, 15021, 15022, 15030, 15031, 15032,
        15033, 15040, 15041, 15042, 15050,
    ];
    let ids: std::collections::BTreeSet<_> =
        original.iter().map(|n| n["id"].as_str().unwrap()).collect();
    assert_eq!(ids.len(), 18);
    for id in expected {
        assert!(ids.contains(format!("DER-{id}").as_str()));
    }
    let receipt_locations = read("dag/derivations/lean_receipt_relocations.json");
    for entry in original {
        let node = nodes.iter().find(|n| n["id"] == entry["id"]).unwrap();
        assert_eq!(node["holds_on"], entry["holds_on"]);
        let current = &node["artifacts"];
        for key in ["lean_file", "lean_module", "rust_modules", "doc_refs"] {
            assert_eq!(current[key], entry[key], "{}: {key}", entry["id"]);
        }
        let original_receipt = entry["receipt_json"].as_str().unwrap();
        let receipt = receipt_locations[original_receipt].as_str().unwrap_or(original_receipt);
        assert_eq!(current["receipt_json"], receipt);
        // The campaign was recorded before the Rust check crates moved under src/.
        let checks: Vec<_> = entry["rust_checks"].as_array().unwrap().iter().map(|path| {
            path.as_str().unwrap().replacen("code/rust/checks/", "code/rust/src/checks/", 1)
        }).collect();
        assert_eq!(current["rust_checks"], serde_json::json!(checks));
        for key in ["lean_file", "receipt_json"] {
            assert!(root.join(current[key].as_str().unwrap()).is_file());
        }
        for key in ["rust_modules", "rust_checks", "doc_refs"] {
            for path in current[key].as_array().unwrap() {
                assert!(root.join(path.as_str().unwrap()).is_file(), "missing {path}");
            }
        }
        assert!(dag["edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["to"] == entry["id"] && e["kind"] == "supplies_terms"));
    }
    for id in manifest["open_obligations"].as_array().unwrap() {
        let node = nodes.iter().find(|n| n["id"] == *id).unwrap();
        assert_eq!(
            node["bucket"], "OWED",
            "{id} was closed by a bounded review"
        );
    }
}

#[test]
fn real_lean_capacity_mutations_and_finite_rust_comparison() {
    if !gate_on("real_lean_capacity_mutations_and_finite_rust_comparison") {
        return;
    }
    let source = HARNESS.original();
    let control = HARNESS.compile(&source);
    assert!(control.ok(), "unmodified control failed: {}", control.out);
    for (label, old, new) in MUTATIONS {
        let result = HARNESS.compile(&source.replacen(old, new, 1));
        assert!(!result.ok(), "{label} unexpectedly compiled");
        assert!(
            result.out.contains("error:"),
            "{label} had no Lean diagnostic"
        );
    }

    // Compare all 341 binary report/readout tables of lengths 0..4, including
    // an actual capacity refusal (cap=2) rather than just an unbounded proof.
    let suffix = r#"
open WitnessedDifference.EngineObstructionGate
open WitnessedDifference.EngineCertificateBoundary
def boundaryCensus : IO Unit := do
  IO.println s!"HCAP|{maxRecords}"
  for n in List.range 5 do
    for qm in List.range (2^n) do
      for am in List.range (2^n) do
        let q : Fin n → Bool := fun i => qm.testBit i.val
        let a : Fin n → Bool := fun i => am.testBit i.val
        let result := decideTable n q a
        let line := match result with
          | .inl f => s!"HBOUND|{n}|{qm}|{am}|F|{checkFactorRows maxRecords q a f.rows}|{checkFactorRows 2 q a f.rows}"
          | .inr r => s!"HBOUND|{n}|{qm}|{am}|R|{r.i.val}|{r.j.val}|{checkMinResidue maxRecords q a r.i r.j}|{checkMinResidue 2 q a r.i r.j}"
        IO.println line
  let q : Fin 1 → Bool := fun _ => false
  let a : Fin 1 → Bool := fun _ => false
  for rows in [[(false, false), (false, false)], [(false, false), (true, true)], [(false, true)]] do
    IO.println s!"HBAD|{checkFactorRows maxRecords q a rows}"
#eval boundaryCensus
"#;
    let lean = HARNESS.compile(&format!("{source}\n{suffix}"));
    assert!(lean.ok(), "Lean census failed: {}", lean.out);
    let cap_line = format!("HCAP|{MAX_RECORDS}");
    assert_eq!(
        lean.out.lines().find(|l| l.starts_with("HCAP|")),
        Some(cap_line.as_str())
    );
    let actual: Vec<_> = lean
        .out
        .lines()
        .filter(|l| l.starts_with("HBOUND|"))
        .collect();
    let mut expected = Vec::new();
    for n in 0usize..=4 {
        for qm in 0usize..(1 << n) {
            for am in 0usize..(1 << n) {
                let q: Vec<_> = (0..n).map(|i| qm & (1 << i) != 0).collect();
                let a: Vec<_> = (0..n).map(|i| am & (1 << i) != 0).collect();
                let bounded = n <= 2;
                match decide_table(&q, &a).expect("small table") {
                    TableDecision::Factor(f) => {
                        assert_eq!(verify_factor_witness(&q, &a, &f), Ok(true));
                        expected.push(format!("HBOUND|{n}|{qm}|{am}|F|true|{bounded}"));
                    }
                    TableDecision::MinResidue(r) => {
                        assert_eq!(verify_min_residue_witness(&q, &a, &r), Ok(true));
                        expected.push(format!(
                            "HBOUND|{n}|{qm}|{am}|R|{}|{}|true|{bounded}",
                            r.i, r.j
                        ));
                    }
                }
            }
        }
    }
    assert_eq!(actual.len(), 341);
    assert_eq!(actual, expected);
    // Duplicate keys, an unseen key and a substituted readout are rejected by
    // both independently executed checks, not only by the constructors.
    let bad_rows = [
        vec![(false, false), (false, false)],
        vec![(false, false), (true, true)],
        vec![(false, true)],
    ];
    for rows in bad_rows {
        let witness = FactorWitness {
            inventory_len: 1,
            rows,
            authority_effect: AuthorityEffect::None,
        };
        assert_eq!(
            verify_factor_witness(&[false], &[false], &witness),
            Ok(false)
        );
    }
    let rejected: Vec<_> = lean
        .out
        .lines()
        .filter(|l| l.starts_with("HBAD|"))
        .collect();
    assert_eq!(rejected, vec!["HBAD|false"; 3]);
}
