//! Milestone m1: classical relational contracts from the pinned source yaml.
//! One test function per owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, blob_at, check_owed_node, node, parsed, read, receipt_rows, source_repo, ReceiptRow, CONTRACT_COMMIT as COMMIT,
};
use std::path::Path;

const CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_snf_retirement_m1.rs";
const NOTE: &str = "dag/derivations/10_snf_retirement/m1_classical_contracts.md";

struct Obl {
    id: &'static str,
    obl: &'static str,
    stem: &'static str,
    /// Source sentences the statement words differently, as (source, statement).
    edits: &'static [(&'static str, &'static str)],
}

const OBLS: [Obl; 11] = [
    Obl { id: "OWE-7000", obl: "1nf.set_semantics_and_domain_admissibility", stem: "1nf", edits: &[] },
    Obl { id: "OWE-7001", obl: "2nf.partial_dependency_elimination", stem: "2nf", edits: &[] },
    Obl { id: "OWE-7002", obl: "3nf.zaniolo_membership", stem: "3nf", edits: &[] },
    Obl { id: "OWE-7003", obl: "4nf.fagin_multivalued_dependency_theorem", stem: "4nf", edits: &[] },
    Obl { id: "OWE-7004", obl: "5nf.fagin_project_join_theorem", stem: "5nf", edits: &[] },
    Obl { id: "OWE-7005", obl: "6nf.trivial_jd_characterization", stem: "6nf", edits: &[] },
    Obl { id: "OWE-7006", obl: "bcnf.functional_dependency_superkey_condition", stem: "bcnf", edits: &[("The Lean theorem bcnf_implies_3nf shows", "The source Lean theorem bcnf_implies_3nf, recorded open as OWE-4378, shows")] },
    Obl { id: "OWE-7007", obl: "dknf.fagin_ultimate_normal_form", stem: "dknf", edits: &[] },
    Obl { id: "OWE-7008", obl: "eknf.subsumption_of_3nf", stem: "eknf", edits: &[] },
    Obl { id: "OWE-7009", obl: "etnf.between_4nf_and_5nf", stem: "etnf", edits: &[("does not prove those inclusions", "does not establish those inclusions")] },
    Obl { id: "OWE-7010", obl: "nf2.nest_unnest_algebraic_isomorphism", stem: "nf2", edits: &[] },
];

const BARE: [&str; 3] = ["0nf", "rfnf", "sknf"];

fn blob(repo: &Path, path: &str) -> Vec<u8> {
    blob_at(repo, COMMIT, path)
}

fn collapse(raw: &str) -> String {
    let mut out = String::new();
    let mut gap = false;
    for c in raw.chars() {
        if c.is_whitespace() {
            if !gap && !out.is_empty() {
                out.push(' ');
                gap = true;
            }
        } else {
            out.push(c);
            gap = false;
        }
    }
    out.trim().to_string()
}

fn obligation_text(yaml: &str, id: &str) -> String {
    let marker = format!("- id: {id}");
    let rest = yaml.split_once(&marker).unwrap_or_else(|| panic!("yaml has no {id}")).1;
    let after = rest.split_once("statement:").unwrap_or_else(|| panic!("{id} has no statement")).1;
    let after = after.trim_start_matches([' ', '\t', '\r', '\n']);
    let raw = if let Some(body) = after.strip_prefix('\'') {
        let mut parts = Vec::new();
        for (i, line) in body.split('\n').enumerate() {
            let line = line.trim_end_matches('\r');
            if i == 0 {
                parts.push(line.trim_end().to_string());
                continue;
            }
            if line.trim() == "'" {
                break;
            }
            if line.trim().is_empty() {
                continue;
            }
            parts.push(line.trim().to_string());
        }
        parts.join(" ").replace("''", "'")
    } else {
        after.split('\n').next().unwrap().trim_end_matches('\r').trim().to_string()
    };
    collapse(&raw)
}

fn classical_rows() -> Vec<ReceiptRow> {
    receipt_rows("| normal_forms/nf.classical.")
}

fn check_obl(obl: &Obl) {
    let dag = parsed("dag/derivation_dag.json");
    let spine = parsed("dag/codex_spine.json");
    let ledger = read("atlas/atlas_claim_ledger.md");
    check_owed_node(&dag, &spine, &ledger, obl.id, CHECK);
    let statement = node(&dag, obl.id).g("statement").as_str().unwrap();
    if obl.id == "OWE-7006" {
        let cited = dag.g("edges").items().iter().any(|e| {
            e.g("from").as_str() == Some("OWE-4378") && e.g("to").as_str() == Some("OWE-7006") && e.g("kind").as_str() == Some("motivates_bridge")
        });
        assert!(cited, "OWE-7006 names OWE-4378 without a link");
        assert!(node(&dag, "OWE-4378").g("statement").as_str().unwrap_or("").contains("bcnf_implies_3nf"));
    }
    assert!(statement.starts_with(&format!("The contract nf.classical.{} declares obligation {}", obl.stem, obl.obl)), "{}", obl.id);

    let rows = classical_rows();
    let yaml_path = format!("normal_forms/nf.classical.{}.yaml", obl.stem);
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.classical.{}.{ext}", obl.stem);
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, obl.id, "{path}");
        assert!(!row.claim.is_empty(), "{path}");
        assert_clean_doc(&path, &row.claim);
    }
    let atlas = read("atlas/atlas.md");
    assert!(atlas.contains(obl.id), "atlas does not cite {}", obl.id);
    let note = read(NOTE);
    assert!(note.contains(obl.id), "note does not cite {}", obl.id);
    assert_clean_doc("m1 note", &note);

    let Some(repo) = source_repo() else { return };
    let yaml_bytes = blob(&repo, &yaml_path);
    let yaml = String::from_utf8(yaml_bytes.clone()).unwrap();
    let quoted = obligation_text(&yaml, obl.obl);
    let mut expected = quoted;
    for (source, worded) in obl.edits {
        assert!(expected.contains(source), "{} source sentence changed: {source}", obl.id);
        expected = expected.replace(source, worded);
    }
    assert!(!expected.contains("prove"), "{} obligation text contains a banned verb", obl.obl);
    assert!(
        statement.contains(&expected),
        "{} statement does not match the source yaml obligation:\n{expected}",
        obl.id
    );
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.classical.{}.{ext}", obl.stem);
        let row = rows.iter().find(|r| r.path == path).unwrap();
        assert_eq!(sha256_hex(&blob(&repo, &path)), row.sha, "{path} hash drifted from the receipt");
    }
    assert_eq!(sha256_hex(&yaml_bytes), rows.iter().find(|r| r.path == yaml_path).unwrap().sha);
}

#[test]
fn test_owe_7000_1nf_set_semantics() {
    check_obl(&OBLS[0]);
}
#[test]
fn test_owe_7001_2nf_partial_dependency() {
    check_obl(&OBLS[1]);
}
#[test]
fn test_owe_7002_3nf_zaniolo_membership() {
    check_obl(&OBLS[2]);
}
#[test]
fn test_owe_7003_4nf_fagin_mvd() {
    check_obl(&OBLS[3]);
}
#[test]
fn test_owe_7004_5nf_project_join() {
    check_obl(&OBLS[4]);
}
#[test]
fn test_owe_7005_6nf_trivial_jd() {
    check_obl(&OBLS[5]);
}
#[test]
fn test_owe_7006_bcnf_superkey() {
    check_obl(&OBLS[6]);
}
#[test]
fn test_owe_7007_dknf_domain_key() {
    check_obl(&OBLS[7]);
}
#[test]
fn test_owe_7008_eknf_subsumption() {
    check_obl(&OBLS[8]);
}
#[test]
fn test_owe_7009_etnf_between_4nf_and_5nf() {
    check_obl(&OBLS[9]);
}
#[test]
fn test_owe_7010_nf2_nest_unnest() {
    check_obl(&OBLS[10]);
}

#[test]
fn test_m1_receipts_without_open_obligation() {
    let rows = classical_rows();
    assert_eq!(rows.len(), 42, "m1 receipt must have one row for each classical path");
    let mut seen = std::collections::BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
    }
    for stem in BARE {
        for ext in ["md", "svg", "yaml"] {
            let path = format!("normal_forms/nf.classical.{stem}.{ext}");
            let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing {path}"));
            assert_eq!(row.node, "none", "{path}");
            assert!(
                row.claim.contains("does not pin an open obligation"),
                "{path} claim: {}",
                row.claim
            );
        }
    }
    let dag = parsed("dag/derivation_dag.json");
    let got: Vec<&str> = dag
        .g("nodes")
        .items()
        .iter()
        .filter_map(|n| n.g("id").as_str())
        .filter(|id| id.strip_prefix("OWE-").and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (7000..=7049).contains(&n)))
        .collect();
    let expect: Vec<&str> = OBLS.iter().map(|o| o.id).collect();
    assert_eq!(got, expect, "m1 block ids");

    let Some(repo) = source_repo() else { return };
    for row in &rows {
        assert_eq!(sha256_hex(&blob(&repo, &row.path)), row.sha, "{}", row.path);
    }
    for stem in BARE {
        let yaml = String::from_utf8(blob(&repo, &format!("normal_forms/nf.classical.{stem}.yaml"))).unwrap();
        assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
    }
}
