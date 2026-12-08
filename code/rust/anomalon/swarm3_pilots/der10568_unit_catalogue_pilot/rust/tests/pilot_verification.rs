#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use der10568_unit_catalogue_pilot::{
    audit_catalogue_json, audit_cw_dag_ids, check_naive_assumptions, id_in_cw_band,
    parse_lean_axiom_output, run_lean_axiom_census, sha256_hex, transitive_closure_allowed,
    AxiomMask, CatalogueError, CATALOGUE_EXPECTED_SHA256, KNOWN_SOURCE_TYPES,
};

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir.pop();
    dir
}

fn read_real_catalogue() -> Vec<u8> {
    fs::read(repo_root().join("dag/derivations/cw_migration/source/derivation_unit_catalogue.json"))
        .expect("read derivation_unit_catalogue.json")
}

#[test]
fn test_sha256_nist_vectors_and_catalogue_pin() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let raw = read_real_catalogue();
    assert_eq!(raw.len(), 3_951_242);
    assert_eq!(sha256_hex(&raw), CATALOGUE_EXPECTED_SHA256);
}

#[test]
fn test_full_derivation_unit_catalogue_census_and_2x6_contingency() {
    let raw = read_real_catalogue();
    let census = audit_catalogue_json(&raw, Some(CATALOGUE_EXPECTED_SHA256)).unwrap();
    assert_eq!(census.schema_version, "1.1.0");
    assert_eq!(census.total_groups, 8_526);
    assert_eq!(census.total_members, 27_073);
    assert_eq!(census.unique_member_ids, 27_073);
    assert_eq!(census.unit_counts.get("standalone"), Some(&3_255));
    assert_eq!(census.unit_counts.get("source_group"), Some(&5_271));

    // Exact 2x6 contingency match against UnitCataloguePilot.lean
    let expected_sa = [
        ("archive_administration", 186usize),
        ("derivation_candidate", 583),
        ("executable_evidence", 218),
        ("expository_context", 2_059),
        ("literature_scope", 23),
        ("model_contract", 186),
    ];
    let expected_sg_groups = [
        ("archive_administration", 943usize),
        ("derivation_candidate", 1_496),
        ("executable_evidence", 719),
        ("expository_context", 1_428),
        ("literature_scope", 210),
        ("model_contract", 475),
    ];
    let expected_sg_members = [
        ("archive_administration", 6_040usize),
        ("derivation_candidate", 6_811),
        ("executable_evidence", 3_858),
        ("expository_context", 4_372),
        ("literature_scope", 1_018),
        ("model_contract", 1_719),
    ];
    for (cls, n) in expected_sa {
        assert_eq!(census.standalone_groups_by_class.get(cls), Some(&n));
    }
    for (cls, n) in expected_sg_groups {
        assert_eq!(census.source_group_groups_by_class.get(cls), Some(&n));
    }
    for (cls, n) in expected_sg_members {
        assert_eq!(census.source_group_members_by_class.get(cls), Some(&n));
    }

    assert_eq!(census.prefix_counts.get("AUD"), Some(&41));
    assert_eq!(census.prefix_counts.get("CLAIM"), Some(&2));
    assert_eq!(census.prefix_counts.get("REV"), Some(&60));
    assert_eq!(census.prefix_counts.get("SRC"), Some(&26_970));
    assert_eq!(
        census.source_types,
        KNOWN_SOURCE_TYPES.iter().map(|s| (*s).to_string()).collect::<Vec<_>>()
    );
}

#[test]
fn test_host_counterexamples_refute_three_naive_catalogue_claims() {
    let raw = read_real_catalogue();
    let census = audit_catalogue_json(&raw, Some(CATALOGUE_EXPECTED_SHA256)).unwrap();
    let defects = check_naive_assumptions(&census);
    assert_eq!(defects.len(), 3);
    assert_eq!(defects[0].assumption_id, "NAIVE_LEDGER_ROW_COUNT_MATCH");
    assert_eq!(defects[1].assumption_id, "NAIVE_MEMBERS_ONE_IFF_STANDALONE");
    assert_eq!(defects[2].assumption_id, "NAIVE_GRAPH_LINKS_POPULATED");
    assert_eq!(census.single_member_source_groups_same_id, 144);
    assert_eq!(census.single_member_source_groups_clause_id, 115);
    assert_eq!(census.nonzero_graph_links, 0);
}

#[test]
fn test_catalogue_mutations_rejected() {
    let base = br#"{
      "schema_version": "1.1.0",
      "generated_from": "fixture",
      "counts": {
        "archive_administration": 0,
        "derivation_candidate": 0,
        "executable_evidence": 0,
        "expository_context": 1,
        "literature_scope": 0,
        "model_contract": 0
      },
      "unit_counts": {"source_group": 0, "standalone": 1},
      "groups": [{
        "source_group": "AUD-1",
        "unit_kind": "standalone",
        "members": 1,
        "member_ids": ["AUD-1"],
        "classification": "expository_context",
        "signals": ["no_compressed_result_signal"],
        "source_types": ["md"],
        "graph_links": 0
      }]
    }"#;
    let c = audit_catalogue_json(base, None).unwrap();
    assert_eq!(c.total_groups, 1);

    // 1. Bad SHA-256
    assert!(matches!(
        audit_catalogue_json(base, Some("0000")),
        Err(CatalogueError::Sha256Mismatch { .. })
    ));
    // 2. Float literal rejected
    let float_json = br#"{"schema_version":"1.1.0","generated_from":"x","counts":{},"unit_counts":{},"groups":[{"graph_links":0.5}]}"#;
    assert_eq!(audit_catalogue_json(float_json, None), Err(CatalogueError::FloatForbiddenInJson));
    // 3. Mismatched signal -> classification rejected
    let bad_sig = br#"{
      "schema_version":"1.1.0","generated_from":"x",
      "counts":{"archive_administration":0,"derivation_candidate":0,"executable_evidence":0,"expository_context":1,"literature_scope":0,"model_contract":0},
      "unit_counts":{"source_group":0,"standalone":1},
      "groups":[{
        "source_group":"AUD-1","unit_kind":"standalone","members":1,"member_ids":["AUD-1"],
        "classification":"expository_context","signals":["theorem_like_or_compressed_result"],
        "source_types":["md"],"graph_links":0
      }]
    }"#;
    assert!(matches!(audit_catalogue_json(bad_sig, None), Err(CatalogueError::SignalClassMismatch { .. })));
    // 4. Duplicate member_id across groups rejected
    let dup_mid = br#"{
      "schema_version":"1.1.0","generated_from":"x",
      "counts":{"archive_administration":0,"derivation_candidate":0,"executable_evidence":0,"expository_context":2,"literature_scope":0,"model_contract":0},
      "unit_counts":{"source_group":1,"standalone":1},
      "groups":[
        {"source_group":"AUD-1","unit_kind":"standalone","members":1,"member_ids":["AUD-1"],"classification":"expository_context","signals":["no_compressed_result_signal"],"source_types":["md"],"graph_links":0},
        {"source_group":"AUD-2","unit_kind":"source_group","members":1,"member_ids":["AUD-1"],"classification":"expository_context","signals":["no_compressed_result_signal"],"source_types":["md"],"graph_links":0}
      ]
    }"#;
    assert_eq!(audit_catalogue_json(dup_mid, None), Err(CatalogueError::DuplicateMemberId("AUD-1".into())));
}

#[test]
fn test_cw_dag_node_ids_in_allowed_bands_and_mutants_rejected() {
    let dag_text = fs::read_to_string(repo_root().join("dag/derivation_dag.json")).unwrap();
    let ids = audit_cw_dag_ids(&dag_text).unwrap();
    assert_eq!(ids.len(), 136);
    assert!(ids.contains(&"DER-10568".to_string()));
    assert!(ids.contains(&"DER-10538".to_string()));
    assert!(ids.contains(&"OWE-8031".to_string()));
    assert!(id_in_cw_band("DER-10500") && id_in_cw_band("DER-10999"));
    assert!(id_in_cw_band("OWE-8000") && id_in_cw_band("OWE-8999"));
    for bad in ["DER-10499", "DER-11000", "OWE-7999", "OWE-9000", "SRC-10568"] {
        assert!(!id_in_cw_band(bad), "{bad} must be rejected");
    }
    let bad_dag = r#"{"id": "DER-11000", "code": "CW-M17-MUTANT"}"#;
    assert_eq!(audit_cw_dag_ids(bad_dag), Err(CatalogueError::IdOutOfBand("DER-11000".into())));
}

#[test]
fn test_axiom_mask_semilattice_and_choice_contamination() {
    let clean = AxiomMask {
        propext: true,
        quot_sound: false,
        classical_choice: false,
        sorry_ax: false,
        other: BTreeSet::new(),
    };
    let choice_owe8032 = AxiomMask {
        propext: true,
        quot_sound: true,
        classical_choice: true,
        sorry_ax: false,
        other: BTreeSet::new(),
    };
    // Node 0 clean leaf, Node 1 OWE-8032 choice leaf, Node 2 imports [0], Node 3 imports [2, 1]
    let nodes: [(&str, AxiomMask, &[usize]); 4] = [
        ("AtlasSpineLinks", clean.clone(), &[]),
        ("OWE_8032_Rat", choice_owe8032, &[]),
        ("UnitCataloguePilot", clean.clone(), &[0]),
        ("ContaminatedDownstream", clean, &[2, 1]),
    ];
    let out = transitive_closure_allowed(&nodes);
    assert_eq!(out[0], ("AtlasSpineLinks".into(), true));
    assert_eq!(out[1], ("OWE_8032_Rat".into(), false));
    assert_eq!(out[2], ("UnitCataloguePilot".into(), true));
    assert_eq!(out[3], ("ContaminatedDownstream".into(), false));
}

#[test]
fn test_lean_axiom_parser_rejects_classical_choice_and_sorry() {
    let ok = "'T1' does not depend on any axioms\n'T2' depends on axioms: [propext, Quot.sound]\n";
    assert_eq!(parse_lean_axiom_output(ok), Ok(2));

    let with_choice = "'Bad1' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n";
    assert!(matches!(parse_lean_axiom_output(with_choice), Err(CatalogueError::DisallowedLeanAxiom(_))));

    let with_sorry = "'Bad2' depends on axioms: [propext, sorryAx]\n";
    assert!(matches!(parse_lean_axiom_output(with_sorry), Err(CatalogueError::DisallowedLeanAxiom(_))));
}

#[test]
fn test_live_unit_catalogue_pilot_lean_axiom_census() {
    let count = run_lean_axiom_census(
        &repo_root(),
        Path::new("experiments/swarm3/der10568_unit_catalogue_pilot/lean4/UnitCataloguePilot.lean"),
        20,
    )
    .unwrap();
    assert_eq!(count, 20);
}
