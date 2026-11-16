//! Milestone m1: classical relational contracts from the pinned source yaml.
//! One test function per owed id. A test fails when the receipt hash or the
//! obligation text does not match that yaml.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::path::PathBuf;
use std::process::Command;

const COMMIT: &str = "32cd93e9082e0e7b522d0b7183e3fa5b5d654625";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const CHECK: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m1.rs";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const BRANCH_SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";

struct Obl {
    id: &'static str,
    obl: &'static str,
    stem: &'static str,
    paraphrase: bool,
}

const OBLS: [Obl; 11] = [
    Obl { id: "OWE-7000", obl: "1nf.set_semantics_and_domain_admissibility", stem: "1nf", paraphrase: false },
    Obl { id: "OWE-7001", obl: "2nf.partial_dependency_elimination", stem: "2nf", paraphrase: false },
    Obl { id: "OWE-7002", obl: "3nf.zaniolo_membership", stem: "3nf", paraphrase: false },
    Obl { id: "OWE-7003", obl: "4nf.fagin_multivalued_dependency_theorem", stem: "4nf", paraphrase: false },
    Obl { id: "OWE-7004", obl: "5nf.fagin_project_join_theorem", stem: "5nf", paraphrase: false },
    Obl { id: "OWE-7005", obl: "6nf.trivial_jd_characterization", stem: "6nf", paraphrase: false },
    Obl { id: "OWE-7006", obl: "bcnf.functional_dependency_superkey_condition", stem: "bcnf", paraphrase: false },
    Obl { id: "OWE-7007", obl: "dknf.fagin_ultimate_normal_form", stem: "dknf", paraphrase: false },
    Obl { id: "OWE-7008", obl: "eknf.subsumption_of_3nf", stem: "eknf", paraphrase: false },
    Obl { id: "OWE-7009", obl: "etnf.between_4nf_and_5nf", stem: "etnf", paraphrase: true },
    Obl { id: "OWE-7010", obl: "nf2.nest_unnest_algebraic_isomorphism", stem: "nf2", paraphrase: false },
];

const BARE: [&str; 3] = ["0nf", "rfnf", "sknf"];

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

fn parsed(rel: &str) -> J {
    J::parse(&Source::repo().read_text(rel).expect(rel)).expect(rel)
}

struct Row {
    path: String,
    sha: String,
    commit: String,
    date: String,
    claim: String,
    node: String,
}

fn receipt_rows() -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with("| normal_forms/nf.classical.") {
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

fn check_obl(obl: &Obl) {
    let dag = parsed("dag/derivation_dag.json");
    let node = dag
        .g("nodes")
        .items()
        .iter()
        .find(|n| n.g("id").as_str() == Some(obl.id))
        .unwrap_or_else(|| panic!("missing {}", obl.id));
    assert_eq!(node.g("bucket").as_str(), Some("OWED"), "{}", obl.id);
    assert_eq!(node.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"), "{}", obl.id);
    let title = node.g("title").as_str().unwrap();
    let statement = node.g("statement").as_str().unwrap();
    assert!(forbidden_term(title).is_none(), "{} title hits {:?}", obl.id, forbidden_term(title));
    assert!(forbidden_term(statement).is_none(), "{} statement hits {:?}", obl.id, forbidden_term(statement));
    assert!(statement.contains(BRANCH_SENTENCE), "{}", obl.id);
    assert!(statement.contains(BASE), "{}", obl.id);
    let listed = node.g("artifacts").g("rust_checks").items();
    assert!(listed.iter().any(|c| c.as_str() == Some(CHECK)), "{} rust check", obl.id);
    assert!(node.g("artifacts").g("lean_file").as_str().is_none(), "{} must not name a Lean file", obl.id);
    let admitted = node.g("unpriced_inputs_or_admissions").items();
    assert!(
        admitted.iter().any(|a| a.as_str() == Some("recovered_claim_intake_2026_11_16")),
        "{}",
        obl.id
    );
    let linked = dag.g("edges").items().iter().any(|e| {
        e.g("from").as_str() == Some("OWE-3000")
            && e.g("to").as_str() == Some(obl.id)
            && e.g("kind").as_str() == Some("requires_admission")
            && forbidden_term(e.g("note").as_str().unwrap_or("")).is_none()
            && !e.g("note").as_str().unwrap_or("").trim().is_empty()
    });
    assert!(linked, "{} admission edge", obl.id);
    let spine = parsed("dag/codex_spine.json");
    assert_eq!(spine.g("assignments").g(obl.id).as_str(), Some("B-INTAKE"), "{}", obl.id);

    let yaml_path = format!("normal_forms/nf.classical.{}.yaml", obl.stem);
    let yaml_bytes = blob(&yaml_path);
    let yaml = String::from_utf8(yaml_bytes.clone()).unwrap();
    let quoted = obligation_text(&yaml, obl.obl);
    let expected = if obl.paraphrase {
        let source_sentence = "does not prove those inclusions";
        assert!(quoted.contains(source_sentence), "{} source sentence changed", obl.id);
        quoted.replace(source_sentence, "does not establish those inclusions")
    } else {
        assert!(!quoted.contains("prove"), "{} obligation text contains a banned verb", obl.obl);
        quoted
    };
    assert!(
        statement.contains(&expected),
        "{} statement does not match the source yaml obligation:\n{expected}",
        obl.id
    );

    let rows = receipt_rows();
    for ext in ["md", "svg", "yaml"] {
        let path = format!("normal_forms/nf.classical.{}.{ext}", obl.stem);
        let row = rows.iter().find(|r| r.path == path).unwrap_or_else(|| panic!("missing receipt {path}"));
        assert_eq!(row.commit, COMMIT, "{path}");
        assert_eq!(row.date, "2026-11-16", "{path}");
        assert_eq!(row.node, obl.id, "{path}");
        assert!(!row.claim.is_empty(), "{path}");
        assert_eq!(sha256_hex(&blob(&path)), row.sha, "{path} hash drifted from the receipt");
    }
    assert_eq!(sha256_hex(&yaml_bytes), rows.iter().find(|r| r.path == yaml_path).unwrap().sha);

    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(ledger.contains(&format!("## {} · ", obl.id)), "ledger heading {}", obl.id);
    assert!(ledger.contains(BRANCH_SENTENCE), "ledger sentence {}", obl.id);
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    assert!(atlas.contains(obl.id), "atlas does not cite {}", obl.id);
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
    let rows = receipt_rows();
    assert_eq!(rows.len(), 42, "m1 receipt must have one row for each classical path");
    let mut seen = std::collections::BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        assert_eq!(row.commit, COMMIT, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(sha256_hex(&blob(&row.path)), row.sha, "{}", row.path);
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
        let yaml = String::from_utf8(blob(&format!("normal_forms/nf.classical.{stem}.yaml"))).unwrap();
        assert!(!yaml.contains("\n- id:"), "{stem} yaml pins an obligation item");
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
}
