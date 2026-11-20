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

fn paper_roots() -> [std::path::PathBuf; 2] {
    [root().join("atlas/archive/papers"), omega_root().join(PEA_ARCHIVE)]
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

fn collect_files(dir: &Path, paths: &mut BTreeSet<String>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        assert!(!kind.is_symlink(), "archive symlink: {:?}", entry.path());
        if kind.is_dir() {
            collect_files(&entry.path(), paths);
        } else {
            paths.insert(root().relative(&entry.path()));
        }
    }
}

const RETIRED_SOURCE_FILE: &str = "atlas/archive/source/research_response.txt";

const COMBINED_MONOGRAPH_FILES: &[(&str, u64, &str)] = &[
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/docs/claim_code_map.yaml", 28765, "c7d452407935cb4214b116f0b9a104cf3ea2b0fe3557b8b4ad11f960f357b3d7"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/01_the_five_trace_phone_test.ipynb", 19922, "c2339432c14d82cea49ad161325143c6917319a8df6246fa6eb0f64ad87ff78f"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/02_the_evaluator_defect_trichotomy.ipynb", 19461, "f0c00888b6c4ba841bcc08b001b33363a1e379e287d605345ae10322eca7333f"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/03_boundary_slices_and_composition.ipynb", 21078, "8abbca22c45159c213d0554cbe5885a1e0e6e019c27f808a294aee6fd8fdabd3"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/04_why_green_evaluators_can_lie.ipynb", 20212, "456495a7b97f491646767a65c814a79c909a982e50125ccf2840906a93119023"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/05_cancellation_and_poe_vs_moe.ipynb", 18785, "5c778627850c29fce7e7052c19b59eb696c85d45d7f887088829ac38d476a3ed"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/010_lggr_i_evaluated_path_kernels/lean4/lggr_i_evaluated_path_kernels.lean", 24769, "841a9395e143ce7d50f38458dc3f265634dab872a21915c3c6cfbf1029c83778"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/020_lggr_ii_organizational_gluing/jupyter_notebooks/lggr_ii_organizational_gluing.ipynb", 71284, "6af012b5ae20ab70a61764d5d9c176df189400c0aa6d9a8b96dd4749783b88af"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative_change_log.md", 2979, "0156ef35f12da336ff0817f5e0c47c7c9432842b45e79c61431674c5cc174f5c"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/040_lggr_iv_finite_presentations_completion_relative/zenodo_metadata.json", 2259, "971b5c4d5301ace670e9218ae4062544dd8ff2b2780da577a0b674369c1221e3"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/050_lggr_v_local_green_global_red/lean4/PROVENANCE.md", 24420, "cfdabae6ff15aef2c3c1be9b4df4bad2816716806db476d052f61cd373efee20"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_change_log.md", 39607, "08f6c950c4382de428fefabd7dd316943986752470bde2c74cbc3b954480e049"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red_claim_ledger.md", 21966, "81d7eef2e751a8b80cf2c961e11875816fdea38515a3ba0c7023d3d4b18bb1e7"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md", 37126, "0c3058f65686c2077b8cabda3c80cb7a0bd43bb205c9413f2096bbc6a6edac7d"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/050_lggr_v_local_green_global_red/manifest.json", 13032, "cfb691db67c03e695bb848cd5d94947bb614fac0782619c86e4ac5a96235e91d"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing_change_log.md", 3019, "9852b832f6e9f9cc2d42022a1b77e07105688cfda0374e39b1b27e49c4f2ebb1"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/local_green_global_red_monograph_index.md", 13341, "20deb2f5752aae1807bca6933809c1c870344fe8cdc6f036640576d8224b8617"),
    ("atlas/archive/papers/_support/monograph_2026_10_15/README.md", 5535, "6e30a451402cf345e9b6873e537a320cb1a24d5f7bd6c04af489e33d88fc2985"),
    ("atlas/archive/papers/editable_chord_square.md", 2990, "d43bd1ad4ab3e0cdc8a0c50f03c26ca12baeaff2565eef1f68819955cac165f8"),
    ("atlas/archive/papers/hidden_chord_square.md", 2888, "412389aaf15887597c29911cad931ec18579aba64818ffb4cd3787ecfb1e8ec0"),
    ("atlas/archive/papers/priced_hidden_chord_square.md", 2275, "21121442dc6be905ca0e3d006a73835967e30bd49d58d6d9358ce34804896699"),
];

#[test]
fn every_archived_file_retains_its_bytes_and_path() {
    let manifest = review_json("archive_manifest");
    let mut actual = BTreeSet::new();
    for directory in paper_roots() {
        collect_files(&directory, &mut actual);
    }
    let mut recorded = BTreeSet::new();
    let mut retired_seen = false;
    for entry in manifest["files"].as_array().unwrap() {
        let p = safe_relative(&entry["path"]);
        assert!(p.starts_with("atlas/archive/"), "{p}");
        if p == RETIRED_SOURCE_FILE {
            assert!(!retired_seen, "duplicate retired source entry");
            retired_seen = true;
            assert!(
                !lggr_derivations::repo::omega_root()
                    .join("atlas/archive/100_lggr/source")
                    .exists()
            );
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
    assert!(retired_seen, "expected historical source entry in manifest");
    for &(p, expected_bytes, expected_sha256) in COMBINED_MONOGRAPH_FILES {
        assert!(
            recorded.insert(p.to_string()),
            "duplicate combined monograph path: {p}"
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
    let actual_dirs: BTreeSet<String> = paper_roots()
        .into_iter()
        .flat_map(|directory| std::fs::read_dir(directory).unwrap())
        .map(Result::unwrap)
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
