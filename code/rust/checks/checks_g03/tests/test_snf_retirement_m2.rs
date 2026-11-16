//! Milestone m2: epistemic observation contracts from the pinned source yaml.
//! One test function for the owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const COMMIT: &str = "32cd93e9082e0e7b522d0b7183e3fa5b5d654625";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const CHECK: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m2.rs";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const BRANCH_SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";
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

fn source_repo() -> PathBuf {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is not a git checkout: {}", p.display());
        return p;
    }
    let sibling = Source::repo().root().parent().expect("parent").join("simplex-normal-forms");
    assert!(
        sibling.join(".git").exists(),
        "pinned source repo is not beside the worktree at {}",
        sibling.display()
    );
    sibling
}

fn blob(path: &str) -> Vec<u8> {
    let repo = source_repo();
    let spec = format!("{COMMIT}:{path}");
    let out = Command::new("git")
        .args(["-C"])
        .arg(&repo)
        .args(["cat-file", "blob", &spec])
        .output()
        .unwrap_or_else(|err| panic!("git cat-file could not start: {err}"));
    assert!(
        out.status.success(),
        "git cat-file {spec} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

struct Row {
    path: String,
    sha: String,
    commit: String,
    date: String,
    claim: String,
    node: String,
}

fn receipt_rows(prefix: &str) -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with(prefix) {
            continue;
        }
        let cols: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 6, "receipt row needs six columns: {line}");
        rows.push(Row {
            path: cols[0].to_string(),
            sha: cols[1].to_string(),
            commit: cols[2].to_string(),
            date: cols[3].to_string(),
            claim: cols[4].to_string(),
            node: cols[5].to_string(),
        });
    }
    rows
}

fn parsed(rel: &str) -> J {
    J::parse(&Source::repo().read_text(rel).expect(rel)).expect(rel)
}

fn obligation_ids(yaml: &str) -> Vec<String> {
    let mut ids = Vec::new();
    let mut in_block = false;
    for line in yaml.lines() {
        let line = line.trim_end_matches('\r');
        if line == "proof_obligations: []" {
            return ids;
        }
        if line == "proof_obligations:" {
            in_block = true;
            continue;
        }
        if !in_block {
            continue;
        }
        if let Some(rest) = line.strip_prefix("- id:") {
            ids.push(rest.trim().to_string());
        } else if line.starts_with(' ') || line.starts_with('-') || line.is_empty() {
            continue;
        } else {
            break;
        }
    }
    ids
}

fn obligation_fields(yaml: &str, id: &str) -> Vec<(String, String)> {
    let marker = format!("- id: {id}");
    let rest = yaml.split_once(&marker).unwrap_or_else(|| panic!("yaml has no {id}")).1;
    let mut out = Vec::new();
    for line in rest.lines() {
        let line = line.trim_end_matches('\r');
        if let Some(body) = line.strip_prefix("  ") {
            assert!(!body.starts_with(' ') && !body.is_empty(), "folded field: {line}");
            let (k, v) = body.split_once(':').unwrap_or_else(|| panic!("field {line}"));
            out.push((k.trim().to_string(), v.trim().to_string()));
        } else if line.trim().is_empty() {
            continue;
        } else {
            break;
        }
    }
    out
}

fn check_owe_7050() {
    let dag = parsed("dag/derivation_dag.json");
    let node = dag
        .g("nodes")
        .items()
        .iter()
        .find(|n| n.g("id").as_str() == Some("OWE-7050"))
        .expect("missing OWE-7050");
    assert_eq!(node.g("bucket").as_str(), Some("OWED"));
    assert_eq!(node.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"));
    assert_eq!(node.g("code").as_str(), Some("SNF-M2-NARNF"));
    assert_eq!(node.g("layer").as_str(), Some("6_OWED_BRIDGES"));
    let title = node.g("title").as_str().unwrap();
    let statement = node.g("statement").as_str().unwrap();
    assert!(forbidden_term(title).is_none(), "title hits {:?}", forbidden_term(title));
    assert!(forbidden_term(statement).is_none(), "statement hits {:?}", forbidden_term(statement));
    assert!(statement.contains(BRANCH_SENTENCE));
    assert!(statement.contains(BASE));
    assert!(statement.contains("does not discharge the obligation"));
    assert!(statement.contains("No Lean module on this branch states it."));
    let listed = node.g("artifacts").g("rust_checks").items();
    assert!(listed.iter().any(|c| c.as_str() == Some(CHECK)));
    assert!(node.g("artifacts").g("lean_file").as_str().is_none(), "must not name a Lean file");
    let admitted = node.g("unpriced_inputs_or_admissions").items();
    assert!(admitted.iter().any(|a| a.as_str() == Some("recovered_claim_intake_2026_11_16")));
    assert!(node.g("research_map_refs").items().iter().any(|r| r.as_str() == Some("INTAKE-2026-11-16")));
    let linked = dag.g("edges").items().iter().any(|e| {
        e.g("from").as_str() == Some("OWE-3000")
            && e.g("to").as_str() == Some("OWE-7050")
            && e.g("kind").as_str() == Some("requires_admission")
            && forbidden_term(e.g("note").as_str().unwrap_or("")).is_none()
            && !e.g("note").as_str().unwrap_or("").trim().is_empty()
    });
    assert!(linked, "admission edge");
    let spine = parsed("dag/codex_spine.json");
    assert_eq!(spine.g("assignments").g("OWE-7050").as_str(), Some("B-INTAKE"));

    let yaml_path = "normal_forms/nf.epistemic.nar_nf.yaml";
    let yaml = String::from_utf8(blob(yaml_path)).unwrap();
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
    for (_, value) in &fields {
        assert!(forbidden_term(value).is_none(), "obligation field hits a banned term: {value}");
    }

    let rows = receipt_rows("| normal_forms/nf.epistemic.");
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.epistemic.nar_nf.{ext}");
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, "OWE-7050", "{path}");
        assert!(row.claim.contains(WORDING), "{path}");
        assert!(row.claim.contains(OBL_ID), "{path}");
        assert_eq!(sha256_hex(&blob(&path)), row.sha, "{path} hash drifted from the receipt");
    }

    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(ledger.contains("## OWE-7050 · "), "ledger heading");
    let section = ledger.split("## OWE-7050 · ").nth(1).expect("section");
    let section = section.split("\n## ").next().unwrap();
    assert!(section.contains(BRANCH_SENTENCE), "ledger sentence");
    assert!(section.contains(&descriptor), "ledger obligation text");
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    assert!(atlas.contains("OWE-7050"), "atlas does not cite OWE-7050");
    let note = Source::repo()
        .read_text("dag/derivations/10_snf_retirement/m2_epistemic_contracts.md")
        .unwrap();
    assert!(note.contains("OWE-7050"));
    assert!(note.contains(BRANCH_SENTENCE));
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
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
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert_eq!(sha256_hex(&blob(&row.path)), row.sha, "{}", row.path);
    }
    let mut expected = std::collections::BTreeSet::new();
    for stem in STEMS {
        let yaml_path = format!("normal_forms/nf.epistemic.{stem}.yaml");
        let yaml = String::from_utf8(blob(&yaml_path)).unwrap();
        let ids = obligation_ids(&yaml);
        let (node, reason) = if stem == "nar_nf" {
            assert_eq!(ids, vec![OBL_ID.to_string()], "{stem}");
            ("OWE-7050", "narnf.boxed_law_two")
        } else {
            assert!(ids.is_empty(), "{stem} yaml pins an obligation the corpus missed: {ids:?}");
            assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
            let reason = if yaml.contains("\nproof_obligations:") {
                assert!(
                    yaml.lines().any(|line| line.trim_end_matches('\r') == "proof_obligations: []"),
                    "{stem} proof_obligations is not an empty list"
                );
                "proof_obligations list is empty"
            } else {
                "no proof_obligations key"
            };
            ("none", reason)
        };
        for ext in ["md", "svg", "yaml"] {
            let path = format!("normal_forms/nf.epistemic.{stem}.{ext}");
            expected.insert(path.clone());
            let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing {path}"));
            assert_eq!(row.node, node, "{path}");
            if node == "none" {
                assert!(row.claim.contains("does not pin an open obligation"), "{path} claim: {}", row.claim);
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