//! Source preservation and coverage, not a replay of the archived mathematical claims.

use lggr_derivations::repo::{omega_root, PEA_ARCHIVE};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path};

const REVIEW: &str = "dag/derivations/11_archive_papers";

fn root() -> lggr_derivations::repo::Root {
    lggr_derivations::repo::Root
}

fn paper_entries() -> impl Iterator<Item = std::fs::DirEntry> {
    [root().join("atlas/archive/papers"), omega_root().join(PEA_ARCHIVE)]
        .into_iter()
        .flat_map(|directory| std::fs::read_dir(directory).unwrap())
        .map(Result::unwrap)
        .filter(|entry| root().relative(&entry.path()).starts_with("atlas/archive/papers/"))
}

fn json(relative: &str) -> Value {
    serde_json::from_slice(&std::fs::read(root().join(relative)).unwrap()).unwrap()
}

fn review_json(name: &str) -> Value {
    json(&format!("{REVIEW}/{name}.json"))
}

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn safe_relative(value: &Value) -> &str {
    let p = value.as_str().unwrap();
    assert!(
        !p.contains('\\'),
        "use repository-relative slash paths: {p}"
    );
    assert!(
        Path::new(p)
            .components()
            .all(|c| matches!(c, Component::Normal(_))),
        "unsafe path: {p}"
    );
    p
}

fn collect_files(entry: std::fs::DirEntry, paths: &mut BTreeSet<String>) {
    let kind = entry.file_type().unwrap();
    assert!(!kind.is_symlink(), "archive symlink: {:?}", entry.path());
    if kind.is_dir() {
        for child in std::fs::read_dir(entry.path()).unwrap() {
            collect_files(child.unwrap(), paths);
        }
    } else {
        paths.insert(root().relative(&entry.path()));
    }
}

const RETIRED_MANIFEST_FILES: &[&str] = &[
    "atlas/archive/source/research_response.txt",
    "atlas/archive/papers/run_cross_deposit_verification.py",
];

const COMBINED_CHORD_SQUARE_FILES: &[(&str, u64, &str)] = &[
    ("atlas/archive/papers/editable_chord_square.md", 2990, "d43bd1ad4ab3e0cdc8a0c50f03c26ca12baeaff2565eef1f68819955cac165f8"),
    ("atlas/archive/papers/hidden_chord_square.md", 2888, "412389aaf15887597c29911cad931ec18579aba64818ffb4cd3787ecfb1e8ec0"),
    ("atlas/archive/papers/priced_hidden_chord_square.md", 2275, "21121442dc6be905ca0e3d006a73835967e30bd49d58d6d9358ce34804896699"),
];

#[test]
fn every_archived_file_retains_its_bytes_and_path() {
    let manifest = review_json("archive_manifest");
    let mut actual = BTreeSet::new();
    for entry in paper_entries() {
        collect_files(entry, &mut actual);
    }
    let mut recorded = BTreeSet::new();
    let mut retired_seen = BTreeSet::new();
    for entry in manifest["files"].as_array().unwrap() {
        let p = safe_relative(&entry["path"]);
        assert!(p.starts_with("atlas/archive/"), "{p}");
        if RETIRED_MANIFEST_FILES.contains(&p) {
            assert!(
                retired_seen.insert(p.to_string()),
                "duplicate retired manifest entry: {p}"
            );
            assert!(!root().join(p).exists(), "retired path still exists: {p}");
            continue;
        }
        assert!(
            recorded.insert(p.to_string()),
            "duplicate manifest path: {p}"
        );
        let bytes = std::fs::read(root().join(p)).unwrap();
        assert_eq!(bytes.len() as u64, entry["bytes"].as_u64().unwrap(), "{p}");
        assert_eq!(hash(&bytes), entry["sha256"].as_str().unwrap(), "{p}");
    }
    assert_eq!(
        retired_seen.len(),
        RETIRED_MANIFEST_FILES.len(),
        "expected all retired entries in manifest"
    );
    assert!(
        !lggr_derivations::repo::omega_root()
            .join("atlas/archive/005_local_green_global_red_lggr/source")
            .exists()
    );
    assert!(
        !lggr_derivations::repo::omega_root()
            .join("atlas/archive/005_local_green_global_red_lggr/_support")
            .exists()
    );
    for &(p, expected_bytes, expected_sha256) in COMBINED_CHORD_SQUARE_FILES {
        assert!(
            recorded.insert(p.to_string()),
            "duplicate combined chord-square path: {p}"
        );
        let bytes = std::fs::read(root().join(p)).unwrap();
        assert_eq!(bytes.len() as u64, expected_bytes, "{p}");
        assert_eq!(hash(&bytes), expected_sha256, "{p}");
    }
    assert_eq!(actual, recorded, "archive paths added, removed or renamed");
}

#[test]
fn each_paper_and_source_assertion_is_indexed_once() {
    let inventory = review_json("paper_inventory");
    let d = json("dag/derivation_dag.json");
    let nodes: BTreeMap<&str, &Value> = d["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n["layer"] == "archive_papers")
        .map(|n| (n["id"].as_str().unwrap(), n))
        .collect();
    let actual_dirs: BTreeSet<String> = paper_entries()
        .filter(|e| e.file_type().unwrap().is_dir())
        .map(|e| e.file_name().into_string().unwrap())
        .filter(|name| name != "_support")
        .collect();
    let mut recorded_dirs = BTreeSet::new();
    let mut recorded_ids = BTreeSet::new();
    for paper in inventory["papers"].as_array().unwrap() {
        let key = paper["key"].as_str().unwrap();
        assert!(
            recorded_dirs.insert(key.to_string()),
            "duplicate paper {key}"
        );
        let manuscript = safe_relative(&paper["manuscript"]);
        assert_eq!(
            hash(&std::fs::read(root().join(manuscript)).unwrap()),
            paper["manuscript_sha256"].as_str().unwrap()
        );
        assert!(root()
            .join(safe_relative(&paper["derivation_review"]))
            .is_file());
        assert_eq!(paper["full_subsumption_established"], false);
        assert!(!paper["claim_ids"].as_array().unwrap().is_empty());
        for id in paper["claim_ids"].as_array().unwrap() {
            let id = id.as_str().unwrap();
            assert!(recorded_ids.insert(id), "duplicate paper assertion {id}");
            assert_eq!(nodes[id]["paper_key"], key, "{id}");
            assert_eq!(
                nodes[id]["derivation_review"], paper["derivation_review"],
                "{id}"
            );
        }
    }
    assert_eq!(actual_dirs, recorded_dirs);
    assert_eq!(nodes.keys().copied().collect::<BTreeSet<_>>(), recorded_ids);
}

#[test]
fn source_passages_match_lines_and_have_complete_display_formulas() {
    let d = json("dag/derivation_dag.json");
    for n in d["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n["layer"] == "archive_papers")
    {
        let id = n["id"].as_str().unwrap();
        let source = &n["source_record"];
        let p = safe_relative(&source["path"]);
        let content = std::fs::read_to_string(root().join(p)).unwrap();
        let lines: Vec<&str> = content.lines().collect();
        let a = source["start_line"].as_u64().unwrap() as usize;
        let b = source["end_line"].as_u64().unwrap() as usize;
        assert!(
            a > 0 && b >= a && b <= lines.len(),
            "{id}: invalid source range"
        );
        let excerpt = lines[a - 1..b].join("\n");
        assert_eq!(
            excerpt,
            source["text"].as_str().unwrap(),
            "{id}: stale source passage"
        );
        assert_eq!(
            hash(excerpt.as_bytes()),
            source["sha256"].as_str().unwrap(),
            "{id}"
        );
        if source["kind"] == "NAMED_MANUSCRIPT_CLAIM" {
            assert_eq!(
                n["statement"], source["text"],
                "{id}: named assertion must retain its statement"
            );
            assert_eq!(
                excerpt.matches("$$").count() % 2,
                0,
                "{id}: truncated display formula"
            );
            assert_eq!(
                excerpt.matches("\\[").count(),
                excerpt.matches("\\]").count(),
                "{id}: truncated display formula"
            );
        }
    }
}

/// Independently scan the current standalone source ledgers. Historical ledgers
/// and non-ID tables are not substituted for the current source assertions.
#[test]
fn every_numbered_source_ledger_row_is_registered() {
    let inventory = review_json("paper_inventory");
    let d = json("dag/derivation_dag.json");
    let mut recorded = BTreeMap::new();
    for n in d["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n["source_record"]["kind"] == "CLAIM_LEDGER_ROW")
    {
        let s = &n["source_record"];
        let key = (
            s["path"].as_str().unwrap().to_string(),
            s["start_line"].as_u64().unwrap(),
        );
        assert!(
            recorded.insert(key, n).is_none(),
            "duplicate ledger source row"
        );
    }
    let mut expected = BTreeSet::new();
    for paper in inventory["papers"].as_array().unwrap() {
        let Some(p) = paper["ledger"].as_str() else {
            continue;
        };
        let source = std::fs::read_to_string(root().join(p)).unwrap();
        let mut numbered_table = false;
        for (i, line) in source.lines().enumerate() {
            if !line.starts_with('|') {
                numbered_table = false;
                continue;
            }
            let first = line
                .split('|')
                .nth(1)
                .unwrap()
                .trim()
                .trim_matches(['`', '*']);
            if matches!(first, "ID" | "Claim ID" | "#") {
                numbered_table = true;
                continue;
            }
            if line.chars().all(|c| c.is_whitespace() || "|:-".contains(c)) {
                continue;
            }
            if numbered_table {
                let key = (p.to_string(), (i + 1) as u64);
                assert!(expected.insert(key.clone()));
                let n = recorded
                    .get(&key)
                    .unwrap_or_else(|| panic!("unregistered row: {p}:{}", i + 1));
                assert_eq!(n["source_record"]["text"], line);
                assert_eq!(n["source_record"]["source_id"], first);
                assert!(n["source_record"]["fields"].as_object().unwrap().len() >= 2);
            }
        }
    }
    assert_eq!(expected, recorded.keys().cloned().collect());
}

#[test]
fn comparisons_resolve_to_pinned_evidence_without_promoting_proofs() {
    let inventory = review_json("paper_inventory");
    let snapshot = review_json("omega_snapshot");
    let manifest = review_json("archive_manifest");
    let d = json("dag/derivation_dag.json");
    let pin = snapshot["commit"].as_str().unwrap();
    assert_eq!(inventory["omega_commit"], pin);
    assert_eq!(d["archive_review"]["omega_commit"], pin);
    assert_eq!(inventory["lggr_commit"], manifest["commit"]);
    let omega: BTreeSet<&str> = snapshot["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n["id"].as_str().unwrap())
        .collect();
    assert_eq!(omega.len(), snapshot["nodes"].as_array().unwrap().len());
    let all: BTreeMap<&str, &Value> = d["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| (n["id"].as_str().unwrap(), n))
        .collect();
    for n in all.values().filter(|n| n["layer"] == "archive_papers") {
        let id = n["id"].as_str().unwrap();
        assert_eq!(
            n["status"], "ARCHIVED_UNREPLAYED",
            "{id}: requires an explicit reviewed promotion"
        );
        for field in ["lean_theorems", "rust_tests", "depends_on"] {
            assert!(
                n[field].as_array().unwrap().is_empty(),
                "{id}: comparison is not proof evidence"
            );
        }
        assert_eq!(n["claim_correspondence"], "NOT_APPLICABLE");
        let c = &n["omega_comparison"];
        assert_eq!(c["commit"], pin);
        assert_eq!(c["evidence_level"], "SOURCE_COMPARISON_NOT_REPLAY");
        assert!(matches!(
            c["status"].as_str().unwrap(),
            "STRUCTURAL_MATCH"
                | "PARTIAL_RECONSTRUCTION"
                | "RELATED_ONLY"
                | "NOT_ESTABLISHED"
                | "NONPROOF_SOURCE_RECORD"
                | "NOT_A_MATHEMATICAL_DERIVATION"
        ));
        for candidate in c["candidates"].as_array().unwrap() {
            assert!(
                omega.contains(candidate.as_str().unwrap()),
                "{id}: missing candidate {candidate}"
            );
        }
        for related in n["local_related_claims"].as_array().unwrap() {
            assert!(
                all.contains_key(related.as_str().unwrap()),
                "{id}: missing local relation"
            );
        }
        if let Some(alias) = n["source_ledger_alias"].as_str() {
            assert_eq!(all[alias]["paper_key"], n["paper_key"]);
            assert_eq!(all[alias]["source_record"]["kind"], "CLAIM_LEDGER_ROW");
        }
        let source = &n["source_record"];
        let expected = format!(
            "https://github.com/dbccpage/local_green_global_red_lggr/blob/{}/{}#L{}-L{}",
            manifest["commit"].as_str().unwrap(),
            source["path"].as_str().unwrap(),
            source["start_line"],
            source["end_line"]
        );
        assert_eq!(source["url"], expected, "{id}: source URL is not pinned");
    }
    for p in inventory["papers"].as_array().unwrap() {
        let candidates: BTreeSet<&str> = p["candidates"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c.as_str().unwrap())
            .collect();
        assert!(candidates.is_subset(&omega));
        for id in p["claim_ids"].as_array().unwrap() {
            for candidate in all[id.as_str().unwrap()]["omega_comparison"]["candidates"]
                .as_array()
                .unwrap()
            {
                assert!(
                    candidates.contains(candidate.as_str().unwrap()),
                    "paper index misses {candidate}"
                );
            }
        }
    }
    for n in snapshot["nodes"].as_array().unwrap() {
        for artifact in n["artifacts"].as_array().unwrap() {
            assert_eq!(artifact["exists"], true);
            let p = safe_relative(&artifact["path"]);
            assert_eq!(
                artifact["url"],
                format!("https://github.com/dbccpage/omega_codex/blob/{pin}/{p}")
            );
            for (field, length) in [("sha256", 64), ("git_blob", 40)] {
                let digest = artifact[field].as_str().unwrap();
                assert_eq!(digest.len(), length);
                assert!(digest.bytes().all(|b| b.is_ascii_hexdigit()));
            }
        }
    }
}
