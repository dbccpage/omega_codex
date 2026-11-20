//! Milestone m2: epistemic observation contracts from the pinned source yaml.
//! One test function for the owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, blob_at, check_owed_node, node, obligation_fields, obligation_ids, parsed, read, receipt_rows, source_repo,
    CONTRACT_COMMIT as COMMIT,
};
use std::path::Path;

const CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_snf_retirement_m2.rs";
const NOTE: &str = "dag/derivations/10_snf_retirement/m2_epistemic_contracts.md";
const WORDING: &str = "src.observation.certified_does_not_authorize is a wording note and is not a node.";
const FRESHNESS_NOTE: &str = "src.observation.freshness_poset_not_declared is a wording note and is not a node.";
const OBL_ID: &str = "narnf.boxed_law_two";

const STEMS: [&str; 14] = [
    "authority",
    "cnf",
    "efnf",
    "enf",
    "freshness",
    "location",
    "nar_nf",
    "observer",
    "odnf",
    "onf",
    "pvnf",
    "replica",
    "snnf",
    "state",
];

fn blob(repo: &Path, path: &str) -> Vec<u8> {
    blob_at(repo, COMMIT, path)
}

fn check_owe_7050() {
    let dag = parsed("dag/derivation_dag.json");
    let spine = parsed("dag/codex_spine.json");
    let ledger = read("atlas/atlas_claim_ledger.md");
    check_owed_node(&dag, &spine, &ledger, "OWE-7050", CHECK);
    let n = node(&dag, "OWE-7050");
    assert_eq!(n.g("code").as_str(), Some("SNF-M2-NARNF"));
    let statement = n.g("statement").as_str().unwrap();
    assert!(statement.starts_with("The contract nf.epistemic.nar_nf declares this proof obligation, whitespace collapsed: id narnf.boxed_law_two, "));

    let rows = receipt_rows("| normal_forms/nf.epistemic.");
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.epistemic.nar_nf.{ext}");
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, "OWE-7050", "{path}");
        assert!(row.claim.contains(WORDING), "{path}");
        assert!(row.claim.contains(OBL_ID), "{path}");
    }
    let atlas = read("atlas/atlas.md");
    assert!(atlas.contains("OWE-7050"), "atlas does not cite OWE-7050");
    let note = read(NOTE);
    assert!(note.contains("OWE-7050"));
    assert!(note.contains(OBL_ID));
    assert_clean_doc("m2 note", &note);

    let Some(repo) = source_repo() else { return };
    let yaml = String::from_utf8(blob(&repo, "normal_forms/nf.epistemic.nar_nf.yaml")).unwrap();
    let fields = obligation_fields(&yaml, OBL_ID);
    let keys: Vec<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(keys, vec!["status", "ref", "section"]);
    let descriptor = format!(
        "id {OBL_ID}, status {}, ref {}, section {}",
        fields[0].1, fields[1].1, fields[2].1
    );
    assert!(
        statement.contains(&descriptor),
        "statement does not match the source yaml obligation:\n{descriptor}"
    );
    assert!(note.contains(&descriptor), "note does not quote the yaml entry");
    for (_, value) in &fields {
        assert_clean_doc("obligation field", value);
    }
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.epistemic.nar_nf.{ext}");
        let row = rows.iter().find(|r| r.path == path).unwrap();
        assert_eq!(sha256_hex(&blob(&repo, &path)), row.sha, "{path} hash drifted from the receipt");
    }
}

#[test]
fn test_owe_7050_narnf_boxed_law_two() {
    check_owe_7050();
}

#[test]
fn test_m2_receipts_without_open_obligation() {
    let rows = receipt_rows("| normal_forms/nf.epistemic.");
    assert_eq!(rows.len(), 42, "m2 receipt must have one row for each epistemic path");
    let classical = receipt_rows("| normal_forms/nf.classical.");
    assert_eq!(classical.len(), 42, "classical receipts must stay in place");
    let mut seen = std::collections::BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert!(row.claim.contains(WORDING), "{} claim: {}", row.path, row.claim);
        assert_clean_doc(&row.path, &row.claim);
    }
    let repo = source_repo();
    if let Some(repo) = &repo {
        for row in &rows {
            assert_eq!(sha256_hex(&blob(repo, &row.path)), row.sha, "{}", row.path);
        }
    }
    let mut expected = std::collections::BTreeSet::new();
    for stem in STEMS {
        let (node, reason) = if stem == "nar_nf" {
            ("OWE-7050", Some("narnf.boxed_law_two"))
        } else {
            ("none", None)
        };
        let reason = match &repo {
            None => reason,
            Some(repo) => {
                let yaml = String::from_utf8(blob(repo, &format!("normal_forms/nf.epistemic.{stem}.yaml"))).unwrap();
                let ids = obligation_ids(&yaml);
                if stem == "nar_nf" {
                    assert_eq!(ids, vec![OBL_ID.to_string()], "{stem}");
                    reason
                } else {
                    assert!(ids.is_empty(), "{stem} yaml pins an obligation the corpus missed: {ids:?}");
                    assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
                    if yaml.contains("\nproof_obligations:") {
                        assert!(
                            yaml.lines().any(|line| line.trim_end_matches('\r') == "proof_obligations: []"),
                            "{stem} proof_obligations is not an empty list"
                        );
                        Some("proof_obligations list is empty")
                    } else {
                        Some("no proof_obligations key")
                    }
                }
            }
        };
        for ext in ["md", "svg", "yaml"] {
            let path = format!("normal_forms/nf.epistemic.{stem}.{ext}");
            expected.insert(path.clone());
            let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing {path}"));
            assert_eq!(row.node, node, "{path}");
            if node == "none" {
                assert!(row.claim.contains("does not pin an open obligation"), "{path} claim: {}", row.claim);
            }
            if let Some(reason) = reason {
                assert!(row.claim.contains(reason), "{path} claim: {}", row.claim);
            }
            if stem == "freshness" {
                assert!(row.claim.contains(FRESHNESS_NOTE), "{path}");
            }
        }
    }
    let got: std::collections::BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got, expected, "epistemic receipt paths");

    let dag = parsed("dag/derivation_dag.json");
    let got: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7050..=7099).contains(&n)))
        .collect();
    assert_eq!(got, vec!["OWE-7050"], "m2 block ids");
}