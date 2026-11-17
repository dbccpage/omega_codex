//! Milestone m12: root files and scripts.
//! Every receipt is none. The reason is an entry document, a license,
//! an ignore rule, package metadata, or a smoke script. The test fails
//! when a path lacks that receipt, when a DAG node is added, when a
//! Lean file is added, or when a ledger claim row is added.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m12_root_files.md";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const PRIOR: &str = "4ca024b04e32288334a7b4fc3894ecd1927950af";
const MILESTONE: &str = "92417219433ec6a6fc80e210bc2842f5f2028705";

const ALLOWED: [&str; 4] = [
    "atlas/atlas.md",
    "code/rust/checks/checks_g03/tests/test_snf_retirement_m12.rs",
    "dag/derivations/10_snf_retirement/m12_root_files.md",
    "dag/derivations/10_snf_retirement/source_file_receipts.md",
];

const REASONS: [&str; 5] = ["entry document", "license", "ignore rule", "package metadata", "smoke script"];

const MUST_ABSENT: [&str; 5] = [
    "IMPORT_GUIDE.md",
    "pyproject.toml",
    "scripts/browser_smoke.cjs",
    "scripts/http_smoke.py",
    "scripts/installed_smoke.py",
];

const KEPT: [&str; 4] = [".gitattributes", ".gitignore", "LICENSE", "README.md"];

struct Expect {
    path: &'static str,
    sha: &'static str,
    commit: &'static str,
    reason: &'static str,
    claim: &'static str,
    needles: &'static [&'static str],
}

const EXPECT: [Expect; 9] = [
    Expect {
        path: ".gitattributes",
        sha: "7e7aa6df7a137f5c24c4d40f31e394a3799b6faa78cc8c7687a56206cf33ae31",
        commit: "eae17dd09e441288aaea7ace9d5f1c1859abb0ee",
        reason: "ignore rule",
        claim: "The row is none: ignore rule. The file pins LF endings on lean4, code/rust, code/python, and the BQNF fixture json so replay receipts hash working-tree bytes. It pins no obligation.",
        needles: &["Replay receipts hash working-tree bytes.", "eol=lf"],
    },
    Expect {
        path: ".gitignore",
        sha: "9eed3bb5a553a87c3c5c984e66c9fffaf8a3f144e08cf085775ad036a651aa44",
        commit: "73d3df71801edd9119c75c4ff7b744254c79ec04",
        reason: "ignore rule",
        claim: "The row is none: ignore rule. The file lists bytecode, packaging output, coverage caches, target, .lake, and node_modules. It pins no obligation.",
        needles: &["__pycache__/", ".lake/", "node_modules/"],
    },
    Expect {
        path: "IMPORT_GUIDE.md",
        sha: "4a2bd9f590a91b857bc965cfc86b2bea797b21ad5893d4c3f798114a7df56373",
        commit: "3a2b8d864a774821be999dbe02f2b76915c91af8",
        reason: "entry document",
        claim: "The row is none: entry document. The file describes four integration blueprints, a local install check, a deployment guide, and a claim-hygiene quadrant. It pins no obligation.",
        needles: &["Four Concrete Integration Blueprints", "Blueprint 4"],
    },
    Expect {
        path: "LICENSE",
        sha: "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
        commit: "7147fe0266e9027e61682d13613563dc86e24f27",
        reason: "license",
        claim: "The row is none: license. The heading is Apache License, Version 2.0, January 2004. It pins no obligation.",
        needles: &["Apache License", "Version 2.0, January 2004"],
    },
    Expect {
        path: "pyproject.toml",
        sha: "e205ebce78291ac0a3cc1bfc128870ed8f335b8e7f1eafe6644a4474ad22f5d4",
        commit: "452f7912be83a50bda56c659da89cbed5c668abf",
        reason: "package metadata",
        claim: "The row is none: package metadata. The package name is simplex-normal-forms at version 0.1.0, and the license field reads MIT. It pins no obligation.",
        needles: &["name = \"simplex-normal-forms\"", "version = \"0.1.0\"", "license = \"MIT\""],
    },
    Expect {
        path: "README.md",
        sha: "5366ceda554a31acfb797eaff94b4828cc8da0903bf08adc61084e1944f325d7",
        commit: "f5e5da8fb708bfdd1a9168fe776d4ba7e6e4b808",
        reason: "entry document",
        claim: "The row is none: entry document. The file introduces the repository, the studio workbench, and a register of 112 contracts. Its license section names the MIT License. It pins no obligation.",
        needles: &["# Simplex Normal Forms", "112 Contracts", "Released under the [MIT License](LICENSE)."],
    },
    Expect {
        path: "scripts/browser_smoke.cjs",
        sha: "68c3f9076717d42ffd893b4cd23e7f6e31fda7657d9f6dc11507120a0f8a91ed",
        commit: "304709b5ebc1e5fa81300fd367a6fb2a305e3e81",
        reason: "smoke script",
        claim: "The row is none: smoke script. The file drives an isolated headless Chromium check of rendered HTML, JS, and CSS against an HTTPS origin or an HTTP loopback origin. It pins no obligation. The script was not copied.",
        needles: &["isolated headless Chromium", "Use HTTPS or HTTP loopback only"],
    },
    Expect {
        path: "scripts/http_smoke.py",
        sha: "56c315fd5b6c41b4fdda6f858956451ba9579a159d04789ba56ef22a5299c448",
        commit: "a40324ab426448cf9874764ce9807699cc4047e4",
        reason: "smoke script",
        claim: "The row is none: smoke script. The file exercises a running Studio over HTTPS or an HTTP loopback origin and writes a bounded semantic report. It pins no obligation. The script was not copied. This repo does not run Python.",
        needles: &["HTTP and semantic smoke only", "smplxnf-studio"],
    },
    Expect {
        path: "scripts/installed_smoke.py",
        sha: "44ccc9ecfd19575b39b7a492b3c43881ef76d26739ae37ec88247dbc58cafec6",
        commit: "452f7912be83a50bda56c659da89cbed5c668abf",
        reason: "smoke script",
        claim: "The row is none: smoke script. The file checks a wheel-installed package for 112 contracts, fixtures, and an in-memory SQL schema. It pins no obligation. The script was not copied. This repo does not run Python.",
        needles: &["len(_contract_paths(CONTRACTS_DIR)) == 112", "Installed wheel: 112 contracts, fixtures, and SQL schema passed."],
    },
];

struct Row {
    path: String,
    sha: String,
    commit: String,
    date: String,
    claim: String,
    node: String,
}

fn source_repo() -> PathBuf {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is not a git checkout: {}", p.display());
        return p;
    }
    let sibling = Source::repo().root().parent().expect("parent").join("simplex-normal-forms");
    assert!(sibling.join(".git").exists(), "pinned source repo is not beside the worktree at {}", sibling.display());
    sibling
}

fn git_out(root: &std::path::Path, args: &[&str]) -> Vec<u8> {
    let out = Command::new("git").arg("-C").arg(root).args(args).output().unwrap_or_else(|err| panic!("git could not start: {err}"));
    assert!(out.status.success(), "git {} failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr));
    out.stdout
}

fn git_text(args: &[&str]) -> String {
    String::from_utf8(git_out(Source::repo().root(), args)).expect("git output is utf-8")
}

fn git_lines(args: &[&str]) -> Vec<String> {
    git_text(args).lines().map(str::trim).filter(|line| !line.is_empty()).map(str::to_string).collect()
}

fn blob_at(commit: &str, path: &str) -> Vec<u8> {
    let spec = format!("{commit}:{path}");
    git_out(&source_repo(), &["cat-file", "blob", &spec])
}

fn parsed_text(text: &str, what: &str) -> J {
    J::parse(text).unwrap_or_else(|err| panic!("{what} json: {err}"))
}

fn ids_of(dag: &J) -> BTreeSet<String> {
    dag.g("nodes").items().iter().map(|n| n.g("id").as_str().unwrap_or("").to_string()).collect()
}

fn plan_paths() -> Vec<String> {
    let plan = Source::repo().read_text("dag/derivations/10_snf_retirement/PLAN.md").unwrap();
    let start = plan.find("## m12 ").expect("m12 heading");
    let rest = &plan[start..];
    let end = rest.find("## Assignment check").expect("assignment heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for line in section.lines() {
        let line = line.trim().trim_end_matches('\r');
        if let Some(rest) = line.strip_prefix("- `") {
            if let Some(path) = rest.strip_suffix('`') {
                paths.push(path.to_string());
            }
        }
    }
    assert_eq!(paths.len(), 9, "m12 plan path count");
    paths
}

fn inventory_all() -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    for name in ["atlas.tsv", "code.tsv", "dag.tsv", "lean4.tsv", "normal_forms.tsv", "root.tsv", "scripts.tsv", "tests.tsv"] {
        let text = Source::repo().read_text(&format!("dag/derivations/10_snf_retirement/inventory/{name}")).unwrap();
        for line in text.lines() {
            let line = line.trim_end_matches('\r');
            if line.is_empty() || line.starts_with("path") {
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            assert!(cols.len() >= 3, "inventory row {line}");
            let prev = out.insert(cols[0].to_string(), (cols[1].to_string(), cols[2].to_string()));
            assert!(prev.is_none(), "duplicate inventory path {}", cols[0]);
        }
    }
    assert_eq!(out.len(), 510, "inventory path count");
    out
}

fn all_rows() -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    assert!(text.contains("The source tests are m11."));
    assert!(text.contains("The root files and scripts are m12."));
    let mut rows = Vec::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if !line.starts_with("| ") || line.starts_with("| path ") || line.starts_with("| ---") {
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

fn changed_paths() -> BTreeSet<String> {
    // The milestone commit, not a later working tree.
    git_lines(&["diff", "--name-only", PRIOR, MILESTONE]).into_iter().collect()
}

fn oid(spec_or_path: &[&str]) -> String {
    git_text(spec_or_path).trim().to_string()
}

#[test]
fn test_m12_root_files_add_no_node() {
    let paths = plan_paths();
    let pins = inventory_all();
    let rows = all_rows();
    assert_eq!(rows.len(), 510, "every inventory path needs one receipt row");
    let mut seen = BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        let (sha, commit) = pins.get(&row.path).unwrap_or_else(|| panic!("receipt path is not in the inventory: {}", row.path));
        assert_eq!(&row.sha, sha, "{}", row.path);
        assert_eq!(&row.commit, commit, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
    }
    let expect_paths: BTreeSet<String> = paths.iter().cloned().collect();
    let pin_paths: BTreeSet<String> = pins.keys().cloned().collect();
    let got_paths: BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got_paths, pin_paths, "receipt paths must match the inventory");
    assert!(expect_paths.is_subset(&got_paths));
    let m12: Vec<&Row> = rows.iter().filter(|r| expect_paths.contains(&r.path)).collect();
    assert_eq!(m12.len(), 9, "m12 receipt must have one none row for each root or script path");
    for row in &m12 {
        let expect = EXPECT.iter().find(|e| e.path == row.path).unwrap_or_else(|| panic!("no expect for {}", row.path));
        assert!(REASONS.contains(&expect.reason), "{}", row.path);
        assert_eq!(row.sha, expect.sha, "{}", row.path);
        assert_eq!(row.commit, expect.commit, "{}", row.path);
        assert_eq!(row.claim, expect.claim, "{}", row.path);
        assert_eq!(row.node, "none", "{}", row.path);
        assert!(row.claim.starts_with(&format!("The row is none: {}.", expect.reason)), "{}", row.path);
        assert!(row.claim.contains("It pins no obligation."), "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546", "DER-102", "OWE-3540", "OWE-3541"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        assert!(!row.claim.contains("OWE-") && !row.claim.contains("DER-"), "{} none claim names an id", row.path);
        let bytes = blob_at(&row.commit, &row.path);
        assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
        let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
        for needle in expect.needles {
            assert!(src.contains(needle), "{} missing {needle}", row.path);
        }
        if row.path.ends_with(".py") {
            assert!(row.claim.contains("does not run Python"), "{}", row.path);
            assert!(row.claim.contains("was not copied"), "{}", row.path);
        }
        if row.path.ends_with(".cjs") {
            assert!(row.claim.contains("was not copied"), "{}", row.path);
        }
    }
    for path in MUST_ABSENT {
        assert!(!Source::repo().is_file(path), "source file was copied into the worktree: {path}");
    }
    for path in KEPT {
        let on_disk = sha256_hex(&std::fs::read(Source::repo().path(path)).unwrap_or_else(|err| panic!("{path}: {err}")));
        let row = rows.iter().find(|r| r.path == path).unwrap();
        assert_ne!(on_disk, row.sha, "{path} worktree bytes match the source blob");
    }
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked_py = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked_py.is_empty(), "an untracked Python file is present: {untracked_py:?}");
    let lean_changed = git_lines(&["diff", "--name-only", PRIOR, MILESTONE, "--", "*.lean"]);
    assert!(lean_changed.is_empty(), "m12 added or edited a Lean file: {lean_changed:?}");
    let untracked_lean = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.lean"]);
    assert!(untracked_lean.is_empty(), "an untracked Lean file is present: {untracked_lean:?}");
    assert_eq!(oid(&["rev-parse", &format!("{PRIOR}:dag/derivation_dag.json")]), oid(&["rev-parse", &format!("{MILESTONE}:dag/derivation_dag.json")]), "m12 edited the DAG");
    assert_eq!(oid(&["rev-parse", &format!("{PRIOR}:atlas/atlas_claim_ledger.md")]), oid(&["rev-parse", &format!("{MILESTONE}:atlas/atlas_claim_ledger.md")]), "m12 added a ledger claim row");
    let prior_text = git_text(&["show", &format!("{PRIOR}:dag/derivation_dag.json")]);
    let prior = parsed_text(&prior_text, "prior dag");
    let current_text = git_text(&["show", &format!("{MILESTONE}:dag/derivation_dag.json")]);
    let current = parsed_text(&current_text, "milestone dag");
    assert_eq!(ids_of(&current), ids_of(&prior), "m12 added a DAG node");
    let changed = changed_paths();
    let allowed: BTreeSet<String> = ALLOWED.iter().map(|p| (*p).to_string()).collect();
    assert_eq!(changed, allowed, "m12 changed a path outside the root-file receipt");
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in [
        "adds no node",
        "no ledger claim row",
        BASE,
        "entry document, a license, an ignore rule, package metadata, or a smoke script",
        "were not copied",
        "does not run Python",
        "No Lean module is built on this branch.",
        "does not replace them",
        "B-INTAKE",
        "B-GEO",
        "B-PHYS",
        "R1 through R7",
        "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.",
        "None of these receipt rows names them.",
        "no ledger row carries the earlier branch sentence",
        "Apache License, Version 2.0",
        "name MIT",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &m12 {
        assert!(note.contains(&row.path), "note misses {}", row.path);
        assert!(note.contains("none"), "note misses none");
    }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("Root files and scripts.").nth(1).expect("atlas passage");
    assert!(!section.contains("\n### "), "m12 passage must not open a heading");
    for phrase in [
        "adds no node",
        "no ledger claim row",
        "No Lean module is built on this branch.",
        "were not copied",
        "m12_root_files.md",
        "entry document",
        "a license",
        "ignore rule",
        "package metadata",
        "smoke script",
    ] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert!(forbidden_term(section).is_none(), "atlas hits {:?}", forbidden_term(section));
    let toolchain = Source::repo().read_text("lean-toolchain").unwrap();
    assert!(toolchain.contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
}
