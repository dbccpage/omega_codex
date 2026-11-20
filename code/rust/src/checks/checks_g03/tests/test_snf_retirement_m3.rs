//! Milestone m3: derivation contracts from the pinned source yaml.
//! One test function per owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, blob_at, check_owed_node, closing_sentence, node, obligation_fields, obligation_ids, parsed, read, receipt_rows,
    source_repo, CONTRACT_COMMIT as COMMIT,
};
use std::path::Path;

const CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_snf_retirement_m3.rs";
const NOTE: &str = "dag/derivations/10_snf_retirement/m3_derivation_contracts.md";

struct Obl {
    id: &'static str,
    obl: &'static str,
    stem: &'static str,
    code: &'static str,
    title: &'static str,
}

const OBLS: [Obl; 23] = [
    Obl { id: "OWE-7100", obl: "aonf.two_rule_at_an_active_obstruction", stem: "aonf", code: "SNF-M3-AONF-TWO-RULE", title: "Open AONF obligation on the two-rule at an active obstruction" },
    Obl { id: "OWE-7101", obl: "aonf.proposal_is_not_execution", stem: "aonf", code: "SNF-M3-AONF-PROPOSAL", title: "Open AONF obligation on a proposal that is not execution" },
    Obl { id: "OWE-7102", obl: "aonf.extension_resolves", stem: "aonf", code: "SNF-M3-AONF-EXTENSION", title: "Open AONF obligation on extension resolution" },
    Obl { id: "OWE-7103", obl: "aonf.refusal_inert_terminal_absorbing", stem: "aonf", code: "SNF-M3-AONF-REFUSAL", title: "Open AONF obligation on an inert refusal" },
    Obl { id: "OWE-7104", obl: "aonf.station_order_is_supplied_not_derived", stem: "aonf", code: "SNF-M3-AONF-STATION", title: "Open AONF obligation on a supplied station order" },
    Obl { id: "OWE-7105", obl: "apnf.indist_equivalence_theorem", stem: "apnf", code: "SNF-M3-APNF-EQUIV", title: "Open APNF obligation on indistinguishability equivalence" },
    Obl { id: "OWE-7106", obl: "apnf.minimal_countermodel_exhaustion", stem: "apnf", code: "SNF-M3-APNF-EXHAUST", title: "Open APNF obligation on minimal countermodel exhaustion" },
    Obl { id: "OWE-7107", obl: "obnf.identification_always_collides", stem: "obnf", code: "SNF-M3-OBNF-COLLIDE", title: "Open OBNF obligation on identification as a collision" },
    Obl { id: "OWE-7108", obl: "obnf.collision_becomes_obstruction_under_irreflexivity", stem: "obnf", code: "SNF-M3-OBNF-IRREFL", title: "Open OBNF obligation on a collision under irreflexivity" },
    Obl { id: "OWE-7109", obl: "pdnf.irreflexivity_forces_distinctness", stem: "pdnf", code: "SNF-M3-PDNF-DISTINCT", title: "Open PDNF obligation on irreflexivity and distinctness" },
    Obl { id: "OWE-7110", obl: "pdnf.no_witness_on_subsingleton", stem: "pdnf", code: "SNF-M3-PDNF-SUBSINGLETON", title: "Open PDNF obligation on a subsingleton with no witness" },
    Obl { id: "OWE-7111", obl: "pdnf.two_element_realization_classification", stem: "pdnf", code: "SNF-M3-PDNF-TWO", title: "Open PDNF obligation on two-element realization" },
    Obl { id: "OWE-7112", obl: "pdnf.horn_axiom_lattice_classification", stem: "pdnf", code: "SNF-M3-PDNF-HORN", title: "Open PDNF obligation on a Horn axiom lattice" },
    Obl { id: "OWE-7113", obl: "pdnf.morphism_class_initiality", stem: "pdnf", code: "SNF-M3-PDNF-INITIAL", title: "Open PDNF obligation on morphism-class initiality" },
    Obl { id: "OWE-7114", obl: "pdnf.proof_relevant_witness_types", stem: "pdnf", code: "SNF-M3-PDNF-WITNESS", title: "Open PDNF obligation on witness types" },
    Obl { id: "OWE-7115", obl: "rpnf.replay_is_deterministic", stem: "rpnf", code: "SNF-M3-RPNF-REPLAY", title: "Open RPNF obligation on deterministic replay" },
    Obl { id: "OWE-7116", obl: "rpnf.presentation_is_not_admission", stem: "rpnf", code: "SNF-M3-RPNF-PRESENT", title: "Open RPNF obligation on presentation distinct from admission" },
    Obl { id: "OWE-7117", obl: "rpnf.reading_of_admission_unresolved", stem: "rpnf", code: "SNF-M3-RPNF-READING", title: "Open RPNF obligation on an unresolved reading of admission" },
    Obl { id: "OWE-7118", obl: "scnf.first_separation_costs_two_items", stem: "scnf", code: "SNF-M3-SCNF-SEPARATION", title: "Open SCNF obligation on a first separation of two items" },
    Obl { id: "OWE-7119", obl: "scnf.item_count_measure_admits_tied_minimizers", stem: "scnf", code: "SNF-M3-SCNF-TIED", title: "Open SCNF obligation on tied item-count minimizers" },
    Obl { id: "OWE-7120", obl: "scnf.lexicographic_measure_is_unique_up_to_isomorphism", stem: "scnf", code: "SNF-M3-SCNF-LEX", title: "Open SCNF obligation on a lexicographic measure up to isomorphism" },
    Obl { id: "OWE-7121", obl: "scnf.measures_are_declared_not_derived", stem: "scnf", code: "SNF-M3-SCNF-DECLARED", title: "Open SCNF obligation on measures that are declared" },
    Obl { id: "OWE-7122", obl: "sernf.split_retraction_identity", stem: "sernf", code: "SNF-M3-SERNF-RETRACT", title: "Open SERNF obligation on split retraction identity" },
];

const STEMS: [&str; 10] = ["aonf", "apnf", "ignf", "irnf", "lsnf", "obnf", "pdnf", "rpnf", "scnf", "sernf"];
const BARE: [&str; 3] = ["ignf", "irnf", "lsnf"];

fn blob(repo: &Path, path: &str) -> Vec<u8> {
    blob_at(repo, COMMIT, path)
}

fn nodes_for(stem: &str) -> String {
    OBLS.iter().filter(|o| o.stem == stem).map(|o| o.id).collect::<Vec<_>>().join(", ")
}

fn check_obl(obl: &Obl) {
    let dag = parsed("dag/derivation_dag.json");
    let spine = parsed("dag/codex_spine.json");
    let ledger = read("atlas/atlas_claim_ledger.md");
    check_owed_node(&dag, &spine, &ledger, obl.id, CHECK);
    let n = node(&dag, obl.id);
    assert_eq!(n.g("code").as_str(), Some(obl.code), "{}", obl.id);
    assert_eq!(n.g("title").as_str(), Some(obl.title), "{}", obl.id);
    let statement = n.g("statement").as_str().unwrap();
    let head = format!(
        "The contract nf.derivation.{} declares this proof obligation, whitespace collapsed: id {}, status ",
        obl.stem, obl.obl
    );
    assert!(statement.starts_with(&head), "{} statement head", obl.id);

    let rows = receipt_rows("| normal_forms/nf.derivation.");
    let node_cell = nodes_for(obl.stem);
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.derivation.{}.{ext}", obl.stem);
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, node_cell, "{path}");
        assert!(row.claim.contains(obl.obl), "{path} claim: {}", row.claim);
        assert_clean_doc(&path, &row.claim);
    }
    let atlas = read("atlas/atlas.md");
    assert!(atlas.contains(obl.id), "atlas does not cite {}", obl.id);
    let note = read(NOTE);
    assert!(note.contains(obl.id));
    assert!(note.contains(obl.obl));
    assert_clean_doc("m3 note", &note);

    let Some(repo) = source_repo() else { return };
    let yaml = String::from_utf8(blob(&repo, &format!("normal_forms/nf.derivation.{}.yaml", obl.stem))).unwrap();
    let fields = obligation_fields(&yaml, obl.obl);
    let keys: Vec<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(keys, vec!["status", "ref", "section"], "{}", obl.id);
    let descriptor = format!(
        "id {}, status {}, ref {}, section {}",
        obl.obl, fields[0].1, fields[1].1, fields[2].1
    );
    let expected = format!(
        "The contract nf.derivation.{} declares this proof obligation, whitespace collapsed: {descriptor}. The declaration does not discharge the obligation. {}",
        obl.stem,
        closing_sentence(obl.id)
    );
    assert_eq!(statement, expected, "{}", obl.id);
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.derivation.{}.{ext}", obl.stem);
        let row = rows.iter().find(|r| r.path == path).unwrap();
        assert_eq!(sha256_hex(&blob(&repo, &path)), row.sha, "{path} hash drifted from the receipt");
    }
}

#[test]
fn test_owe_7100_aonf_two_rule() { check_obl(&OBLS[0]); }
#[test]
fn test_owe_7101_aonf_proposal() { check_obl(&OBLS[1]); }
#[test]
fn test_owe_7102_aonf_extension() { check_obl(&OBLS[2]); }
#[test]
fn test_owe_7103_aonf_refusal() { check_obl(&OBLS[3]); }
#[test]
fn test_owe_7104_aonf_station() { check_obl(&OBLS[4]); }
#[test]
fn test_owe_7105_apnf_equivalence() { check_obl(&OBLS[5]); }
#[test]
fn test_owe_7106_apnf_exhaustion() { check_obl(&OBLS[6]); }
#[test]
fn test_owe_7107_obnf_collision() { check_obl(&OBLS[7]); }
#[test]
fn test_owe_7108_obnf_irreflexivity() { check_obl(&OBLS[8]); }
#[test]
fn test_owe_7109_pdnf_distinctness() { check_obl(&OBLS[9]); }
#[test]
fn test_owe_7110_pdnf_subsingleton() { check_obl(&OBLS[10]); }
#[test]
fn test_owe_7111_pdnf_two_element() { check_obl(&OBLS[11]); }
#[test]
fn test_owe_7112_pdnf_horn() { check_obl(&OBLS[12]); }
#[test]
fn test_owe_7113_pdnf_initiality() { check_obl(&OBLS[13]); }
#[test]
fn test_owe_7114_pdnf_witness_types() { check_obl(&OBLS[14]); }
#[test]
fn test_owe_7115_rpnf_replay() { check_obl(&OBLS[15]); }
#[test]
fn test_owe_7116_rpnf_presentation() { check_obl(&OBLS[16]); }
#[test]
fn test_owe_7117_rpnf_reading() { check_obl(&OBLS[17]); }
#[test]
fn test_owe_7118_scnf_separation() { check_obl(&OBLS[18]); }
#[test]
fn test_owe_7119_scnf_tied() { check_obl(&OBLS[19]); }
#[test]
fn test_owe_7120_scnf_lexicographic() { check_obl(&OBLS[20]); }
#[test]
fn test_owe_7121_scnf_declared() { check_obl(&OBLS[21]); }
#[test]
fn test_owe_7122_sernf_retraction() { check_obl(&OBLS[22]); }

#[test]
fn test_m3_receipts_without_open_obligation() {
    let rows = receipt_rows("| normal_forms/nf.derivation.");
    assert_eq!(rows.len(), 30, "m3 receipt must have one row for each derivation path");
    assert_eq!(receipt_rows("| normal_forms/nf.classical.").len(), 42, "classical receipts must stay in place");
    assert_eq!(receipt_rows("| normal_forms/nf.epistemic.").len(), 42, "epistemic receipts must stay in place");
    let mut seen = std::collections::BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_clean_doc(&row.path, &row.claim);
    }
    let repo = source_repo();
    let mut expected = std::collections::BTreeSet::new();
    for stem in STEMS {
        let owned: Vec<&Obl> = OBLS.iter().filter(|o| o.stem == stem).collect();
        let bare = BARE.contains(&stem);
        assert_eq!(bare, owned.is_empty(), "{stem}");
        if let Some(repo) = &repo {
            let yaml = String::from_utf8(blob(repo, &format!("normal_forms/nf.derivation.{stem}.yaml"))).unwrap();
            let ids = obligation_ids(&yaml);
            if bare {
                assert!(ids.is_empty(), "{stem} yaml pins an obligation the corpus missed: {ids:?}");
                assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
                assert!(
                    !yaml.lines().any(|line| line.trim_end_matches('\r') == "proof_obligations:" || line.trim_end_matches('\r') == "proof_obligations: []"),
                    "{stem} has a proof_obligations key"
                );
            } else {
                let expect: Vec<&str> = owned.iter().map(|o| o.obl).collect();
                assert_eq!(ids, expect, "{stem} yaml obligation order");
            }
        }
        let node = if bare { "none".to_string() } else { nodes_for(stem) };
        for ext in ["md", "svg", "yaml"] {
            let path = format!("normal_forms/nf.derivation.{stem}.{ext}");
            expected.insert(path.clone());
            let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing {path}"));
            assert_eq!(row.node, node, "{path}");
            if bare {
                assert!(row.claim.contains("does not pin an open obligation"), "{path} claim: {}", row.claim);
                assert!(row.claim.contains("no proof_obligations key"), "{path} claim: {}", row.claim);
            } else {
                for obl in &owned {
                    assert!(row.claim.contains(obl.obl), "{path} claim misses {}", obl.obl);
                }
            }
            if let Some(repo) = &repo {
                assert_eq!(sha256_hex(&blob(repo, &path)), row.sha, "{path}");
            }
        }
    }
    let got: std::collections::BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got, expected, "derivation receipt paths");

    let dag = parsed("dag/derivation_dag.json");
    let got: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7100..=7199).contains(&n)))
        .collect();
    let expect: Vec<&str> = OBLS.iter().map(|o| o.id).collect();
    assert_eq!(got, expect, "m3 block ids");
}
