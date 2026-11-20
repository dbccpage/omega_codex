//! Milestone m12: root files and scripts.
//! Every receipt is none. The reason is an entry document, a license,
//! an ignore rule, CI wiring, package metadata, or a smoke script. The test
//! fails when a path lacks that receipt, when a node or a ledger claim row
//! cites this milestone, or when an untracked Lean or Python file appears.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, assert_clean_prose, atlas_section, blob_at, inventory, parsed, read, receipt_rows, source_repo, strings, worktree_git_lines as git_lines,
    ReceiptRow, PLAN, RECEIPT, OUTSIDE_ARCHIVE, UPSTREAM,
};
use checks_g03::source::Source;
use std::collections::{BTreeMap, BTreeSet};

const NOTE: &str = "dag/derivations/10_snf_retirement/m12_root_files.md";
const CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_snf_retirement_m12.rs";

const REASONS: [&str; 6] = ["entry document", "license", "ignore rule", "CI wiring", "package metadata", "smoke script"];

const MUST_ABSENT: [&str; 6] = [
    ".github/workflows/ci.yml",
    "IMPORT_GUIDE.md",
    "pyproject.toml",
    "scripts/browser_smoke.cjs",
    "scripts/http_smoke.py",
    "scripts/installed_smoke.py",
];

/// Root files the worktree keeps byte for byte. README.md and .gitignore are checked
/// separately: README.md gained a normal-form contracts section in #273, and .gitignore
/// gained local experiments/ run and cache rules on main.
const KEPT: [&str; 2] = [".gitattributes", "LICENSE"];
/// Links the root README.md must carry to the moved contract tree and the Python archive.
const README_LINKS: [&str; 3] = ["](normal_forms/README.md)", "](code/rust/src/checks/normal_forms)", "](atlas/archive/080_simplex_normal_forms_source/code/python)"];
/// Local experiments/ rules added to the root .gitignore on main.
const GITIGNORE_EXPERIMENTS: [&str; 2] = ["experiments/**/runs/", "experiments/**/cache/"];

struct Expect {
    path: &'static str,
    sha: &'static str,
    commit: &'static str,
    reason: &'static str,
    claim: &'static str,
    needles: &'static [&'static str],
}

const EXPECT: [Expect; 10] = [
    Expect {
        path: ".gitattributes",
        sha: "7e7aa6df7a137f5c24c4d40f31e394a3799b6faa78cc8c7687a56206cf33ae31",
        commit: "eae17dd09e441288aaea7ace9d5f1c1859abb0ee",
        reason: "ignore rule",
        claim: "The row is none: ignore rule. The file pins LF endings on lean4, code/rust, code/python, and the BQNF fixture json so replay receipts hash working-tree bytes. It pins no obligation.",
        needles: &["Replay receipts hash working-tree bytes.", "eol=lf"],
    },
    Expect {
        path: ".github/workflows/ci.yml",
        sha: "c56acde40efd8dab627b8b79c16a2ad996cf280cc4f1ad5f4c7777eabac044d0",
        commit: "452f7912be83a50bda56c659da89cbed5c668abf",
        reason: "CI wiring",
        claim: "The row is none: CI wiring. The workflow runs the Python tests on Ubuntu and Windows, runs the Rust tests and the pinned Lean build with an axiom audit for sorryAx, and builds and smoke-tests the wheel. It pins no obligation.",
        needles: &["os: [ubuntu-latest, windows-latest]", "python -m pytest tests code/python -v", "cargo test --locked", "grep -q sorryAx", "python -m build", "scripts/installed_smoke.py"],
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

fn ids_of(dag: &J) -> BTreeSet<String> {
    dag.g("nodes").items().iter().map(|n| n.g("id").as_str().unwrap_or("").to_string()).collect()
}

fn plan_paths() -> Vec<String> {
    let plan = read(PLAN);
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
    assert_eq!(paths.len(), 10, "m12 plan path count");
    paths
}

fn inventory_all() -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    for name in ["atlas.tsv", "code.tsv", "dag.tsv", "lean4.tsv", "normal_forms.tsv", "root.tsv", "scripts.tsv", "tests.tsv"] {
        for (path, pin) in inventory(name) {
            let prev = out.insert(path.clone(), pin);
            assert!(prev.is_none(), "duplicate inventory path {path}");
        }
    }
    assert_eq!(out.len(), 511, "inventory path count");
    out
}

fn all_rows() -> Vec<ReceiptRow> {
    let text = read(RECEIPT);
    assert!(text.contains("The source tests are m11."));
    assert!(text.contains("The root files and scripts are m12."));
    receipt_rows("| ")
}

#[test]
fn test_m12_root_files_add_no_node() {
    let paths = plan_paths();
    let pins = inventory_all();
    let rows = all_rows();
    assert_eq!(rows.len(), 511, "every inventory path needs one receipt row");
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
    let m12: Vec<&ReceiptRow> = rows.iter().filter(|r| expect_paths.contains(&r.path)).collect();
    assert_eq!(m12.len(), 10, "m12 receipt must have one none row for each root or script path");
    let repo = source_repo();
    for row in &m12 {
        let expect = EXPECT.iter().find(|e| e.path == row.path).unwrap_or_else(|| panic!("no expect for {}", row.path));
        assert!(REASONS.contains(&expect.reason), "{}", row.path);
        assert_eq!(row.sha, expect.sha, "{}", row.path);
        assert_eq!(row.commit, expect.commit, "{}", row.path);
        assert_eq!(row.claim, expect.claim, "{}", row.path);
        assert_eq!(row.node, "none", "{}", row.path);
        assert!(row.claim.starts_with(&format!("The row is none: {}.", expect.reason)), "{}", row.path);
        assert!(row.claim.contains("It pins no obligation."), "{}", row.path);
        assert_clean_prose(&format!("{} claim", row.path), &row.claim);
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546", "DER-102", "OWE-3540", "OWE-3541"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        assert!(!row.claim.contains("OWE-") && !row.claim.contains("DER-"), "{} none claim names an id", row.path);
        if let Some(repo) = &repo {
            let bytes = blob_at(repo, &row.commit, &row.path);
            assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
            let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
            for needle in expect.needles {
                assert!(src.contains(needle), "{} missing {needle}", row.path);
            }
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
    // The worktree keeps its own root files: their bytes are the UPSTREAM bytes,
    // not replaced by this milestone. (The worktree LICENSE is the stock Apache
    // 2.0 text, which is byte-identical to the source blob, so "differs from the
    // source blob" is not a usable check.)
    for path in KEPT {
        let on_disk = sha256_hex(&std::fs::read(Source::repo().path(path)).unwrap_or_else(|err| panic!("{path}: {err}")));
        let upstream = sha256_hex(&checks_g03::snf_retirement::git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:{path}")]));
        assert_eq!(on_disk, upstream, "{path} worktree bytes differ from UPSTREAM");
        assert!(rows.iter().any(|r| r.path == path), "{path} has no receipt row");
    }
    // README.md is the worktree's own file. It may gain lines, but it keeps every
    // UPSTREAM line and links the contract tree, the Rust port and the Python archive.
    let readme = read("README.md");
    let upstream_readme = String::from_utf8(checks_g03::snf_retirement::git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:README.md")])).expect("UPSTREAM README.md is utf-8");
    let now: BTreeSet<&str> = readme.lines().collect();
    for line in upstream_readme.lines() {
        assert!(now.contains(line), "README.md lost an UPSTREAM line: {line}");
    }
    for link in README_LINKS {
        assert!(readme.contains(link), "README.md misses the link {link}");
    }
    assert!(rows.iter().any(|r| r.path == "README.md"), "README.md has no receipt row");
    // .gitignore is the worktree's own file. It keeps every UPSTREAM line and adds the
    // local experiments/ run and cache ignore rules.
    let gitignore = read(".gitignore");
    let upstream_gitignore = String::from_utf8(checks_g03::snf_retirement::git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:.gitignore")])).expect("UPSTREAM .gitignore is utf-8");
    let gitignore_now: BTreeSet<&str> = gitignore.lines().collect();
    for line in upstream_gitignore.lines() {
        assert!(gitignore_now.contains(line), ".gitignore lost an UPSTREAM line: {line}");
    }
    for rule in GITIGNORE_EXPERIMENTS {
        assert!(gitignore_now.contains(rule), ".gitignore misses the rule {rule}");
    }
    assert!(rows.iter().any(|r| r.path == ".gitignore"), ".gitignore has no receipt row");
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py", OUTSIDE_ARCHIVE]);
    assert!(added.is_empty(), "a Python file was added outside atlas/archive/: {added:?}");
    let untracked_py = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked_py.is_empty(), "an untracked Python file is present: {untracked_py:?}");
    let untracked_lean = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.lean"]);
    assert!(untracked_lean.is_empty(), "an untracked Lean file is present: {untracked_lean:?}");
    // m12 adds no node and no ledger claim row: no node cites this check or the
    // m12 note, no node is pinned to a root or script path, and the ledger does
    // not cite the note.
    let dag = parsed("dag/derivation_dag.json");
    assert_eq!(ids_of(&dag).len(), 3643, "node count");
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(!strings(n.g("artifacts").g("rust_checks")).iter().any(|c| c == CHECK), "{id} cites the m12 check");
        assert!(!strings(n.g("artifacts").g("doc_refs")).iter().any(|d| d == NOTE), "{id} cites the m12 note");
    }
    let ledger = read("atlas/atlas_claim_ledger.md");
    assert!(!ledger.contains("m12_root_files.md"), "a ledger claim row cites the m12 note");
    assert!(!ledger.contains(CHECK), "a ledger claim row cites the m12 check");
    let note = read(NOTE);
    for phrase in [
        "adds no node",
        "no ledger claim row",
        UPSTREAM,
        "entry document, a license, an ignore rule, CI wiring, package metadata, or a smoke script",
        "were not copied",
        "does not run Python",
        "does not replace them",
        "B-INTAKE",
        "B-GEO",
        "B-PHYS",
        "R1 through R7",
        "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.",
        "None of these receipt rows names them.",
        "Apache License, Version 2.0",
        "name MIT",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &m12 {
        assert!(note.contains(&format!("| {} | none |", row.path)), "note misses {}", row.path);
    }
    assert_clean_doc("m12 note", &note);
    let atlas = read("atlas/atlas.md");
    let section = atlas_section(&atlas, "Root files and scripts");
    for phrase in [
        "Ten pinned paths",
        "adds no node",
        "no ledger claim row",
        "This milestone builds no Lean module.",
        "were not copied",
        "m12_root_files.md",
        "entry document",
        "a license",
        "ignore rule",
        "CI wiring",
        "package metadata",
        "smoke script",
    ] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert_clean_doc("m12 atlas passage", section);
    let toolchain = read("lean-toolchain");
    assert!(toolchain.contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
}
