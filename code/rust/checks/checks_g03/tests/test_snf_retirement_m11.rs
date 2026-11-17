//! Milestone m11: source tests.
//! Each receipt names the node the test exercises, or none when the
//! test is smoke, import wiring, or a forum check. The test fails when
//! a path lacks a receipt row, when a new id is allocated, or when a
//! Python test from this inventory is copied into the worktree.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m11_test_suite.md";
const INVENTORY: &str = "dag/derivations/10_snf_retirement/inventory/tests.tsv";
const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const PRIOR: &str = "6916e66e12e029e524365770b7ebcbac94d1949c";
const MILESTONE: &str = "4ca024b04e32288334a7b4fc3894ecd1927950af";

const ALLOWED: [&str; 4] = [
    "atlas/atlas.md",
    "code/rust/checks/checks_g03/tests/test_snf_retirement_m11.rs",
    "dag/derivations/10_snf_retirement/m11_test_suite.md",
    "dag/derivations/10_snf_retirement/source_file_receipts.md",
];

struct Expect {
    path: &'static str,
    sha: &'static str,
    commit: &'static str,
    claim: &'static str,
    node: &'static str,
    needles: &'static [&'static str],
}

const EXPECT: [Expect; 13] = [
    Expect {
        path: "tests/test_ai_rag_mcp_pipeline.py",
        sha: "0c407a326b4c69f164da60a404397ff212fb6c79eb719ce58fbd59cf2b9ee194",
        commit: "941bcd7d2707ed60d37566d10a80a606dbc97798",
        claim: "The file witnesses a support-size refusal, a subsingleton refusal, an irreflexive self-pair refusal, an obstructed collision, and a certification flag that stays false. Those checks sit on OWE-7322, OWE-7110, OWE-7109, OWE-7108, and OWE-7608. Freshness monotonicity and the self-reference guard are adapter trials and do not add an id.",
        node: "OWE-7322, OWE-7110, OWE-7109, OWE-7108, OWE-7608",
        needles: &["SubsingletonCollapseRefusal", "IrreflexivityViolation", "PromoteToObstruction", "certified_implies_authorized"],
    },
    Expect {
        path: "tests/test_import_flow.py",
        sha: "b62624143f27d09c907b6286ebe856552f1b4c73b16cc79bde2021dee318f170",
        commit: "489f3e19525c41b04894519a22c5dd5cb770d63f",
        claim: "The file is import wiring for four onboarding blueprints. The trials restate checks already recorded in m1 through m10 and do not add an id.",
        node: "none",
        needles: &["IMPORT_GUIDE.md", "Blueprint 1"],
    },
    Expect {
        path: "tests/test_ir_kernel.py",
        sha: "332981cf857be44f213793dc82c05c1be3f73aa3e4f8f59d1d811882886365ae",
        commit: "db4150f2718a31a8109f7b922d89157c39676c7b",
        claim: "The file witnesses a support-size refusal, a subsingleton refusal, an irreflexive self-pair refusal, an obstructed collision, and a certification flag that stays false. Those checks sit on OWE-7322, OWE-7110, OWE-7109, OWE-7108, and OWE-7608. Functional-dependency lowering trials and transport loss-ledger trials are adapter checks and do not add an id.",
        node: "OWE-7322, OWE-7110, OWE-7109, OWE-7108, OWE-7608",
        needles: &["require_support_floor", "SubsingletonCollapseRefusal", "IrreflexivityViolation", "PromoteToObstruction", "certified_implies_authorized"],
    },
    Expect {
        path: "tests/test_ir_lowering.py",
        sha: "40352573d97db469c3bb5bf707c2276b2399f7e14e3dd7415f869df363b649f6",
        commit: "32cd93e9082e0e7b522d0b7183e3fa5b5d654625",
        claim: "Cross-target trials compare the kernel with SQLite triggers. Those trials are adapter smoke and do not add an id. The firewall matrix keeps the certification flag false and sits on OWE-7608.",
        node: "OWE-7608",
        needles: &["compile_to_sqlite_triggers", "certified_implies_authorized"],
    },
    Expect {
        path: "tests/test_ir_subsumption.py",
        sha: "55b87cfdff2ed6f9dd2571f6831c851948953a47f6dc6e9361579ffbdb15c740",
        commit: "32cd93e9082e0e7b522d0b7183e3fa5b5d654625",
        claim: "The poset laws and dead-check trials are adapter checks over contracts already recorded and do not add an id. The firewall matrix keeps the certification flag false and sits on OWE-7608.",
        node: "OWE-7608",
        needles: &["verify_subsumption_poset_laws", "certified_implies_authorized"],
    },
    Expect {
        path: "tests/test_ir_wiring.py",
        sha: "c6f86ebc1f374458de2f854be3adba2ff4023322855a09b6730288af8d442cb3",
        commit: "ce90d22107ab02f5aaebd36491f0f72453000d79",
        claim: "The file checks sequential associativity, severity-join commutativity, loss-chain accumulation, fail-closed short-circuit, and a certification flag that stays false. Those checks sit on OWE-7604, OWE-7605, OWE-7606, OWE-7607, and OWE-7608.",
        node: "OWE-7604, OWE-7605, OWE-7606, OWE-7607, OWE-7608",
        needles: &["eval(seq(seq(A, B), C))", "loss_chain_head_digest", "certified_implies_authorized"],
    },
    Expect {
        path: "tests/test_lowering_scalar_semantics.py",
        sha: "f5f3d3f98f9668f423056bd8d193098476f90516fb2b5ff353a0acd52a2b5608",
        commit: "270c5691355cbee975ff0c93c1c718c098234fad",
        claim: "The file is smoke of scalar equality between the kernel and the SQLite lowering, including missing fields, nulls, and distinct numeric and text keys. It does not exercise an obligation recorded in m1 through m10.",
        node: "none",
        needles: &["test_scalar_fd_equality_matches_python_and_native_sql", "test_transport_protected_values_do_not_collapse_numeric_and_text_keys"],
    },
    Expect {
        path: "tests/test_multi_hop_composition.py",
        sha: "4b690e3a253c8d67ba0845c10240ad7d625b0f4adca4d0d7a3d493905a26be2c",
        commit: "829a1c4c15a826ef395e8312fb3247b31426f5f8",
        claim: "Stage-one trials exercise 3NF synthesis and BCNF leaves. Those checks sit on OWE-7002 and OWE-7006. Streaming repair and refusal trials sit on OWE-7326. Quantile sketches, transport hops, and the freshness poset are adapter trials and do not add an id.",
        node: "OWE-7002, OWE-7006, OWE-7326",
        needles: &["synthesize_3nf_bernstein", "decompose_bcnf_tree", "terminal_route"],
    },
    Expect {
        path: "tests/test_normal_forms.py",
        sha: "0bcda719359f310dca41ddc9583cdadc464567c2b011518a466ec5dd6ce3890e",
        commit: "32cd93e9082e0e7b522d0b7183e3fa5b5d654625",
        claim: "The hygiene scan sits on OWE-7305. The repeated-group split sits on OWE-7000. The project-join screen sits on OWE-7004. The zero-gap terminal sits on OWE-7320. The repair route sits on OWE-7326. Catalog counts, a legacy-token scan, the Hodge terminal, and the freshness example are smoke and do not add an id. The source names a legacy token. This receipt does not copy that token.",
        node: "OWE-7305, OWE-7000, OWE-7004, OWE-7320, OWE-7326",
        needles: &["check_catalog", "normalize_0nf_to_1nf", "evaluate_5nf_project_join_integrity", "verify_zfnf", "terminal_route"],
    },
    Expect {
        path: "tests/test_quantile_boundaries.py",
        sha: "4d7ff36d8f62298ce26a972bca908643eeebf172eff625e907ee6eca58ea349a",
        commit: "8833e4c6b765968dc690e93a7e0e57f3d56531fd",
        claim: "The file is smoke of interval membership through insert, split, merge, and removal on the quantile cochain adapter. It does not exercise an obligation recorded in m1 through m10.",
        node: "none",
        needles: &["verify_quantile_cochain_invariants", "test_adjacent_floats_survive_insert_split_merge_and_removal"],
    },
    Expect {
        path: "tests/test_relational_properties.py",
        sha: "2c25b0e786e3a798b04b033af542554d5fcdc86db6b7d710baed334600957ba8",
        commit: "a0946ba80fb63426fa7a67d7a1d673d8b7d29690",
        claim: "Closure and candidate-key enumeration are adapter checks and do not add an id. The synthesis trials sit on OWE-7002. The decomposition trials sit on OWE-7006. The chase comparison is an adapter check of join verdicts and does not add an id.",
        node: "OWE-7002, OWE-7006",
        needles: &["synthesize_3nf_bernstein", "check_bcnf", "spurious_tuple_witness"],
    },
    Expect {
        path: "tests/test_research_forum.py",
        sha: "94d678fa908c7638aa6853bc844bf104439f8aa4527351de588a2e0b54ffaae4",
        commit: "3a2b8d864a774821be999dbe02f2b76915c91af8",
        claim: "The file is a forum check. It asserts a docs tree is absent. That absence is not an obligation recorded in m1 through m10.",
        node: "none",
        needles: &["test_docs_tree_is_absent"],
    },
    Expect {
        path: "tests/test_streaming_correctness.py",
        sha: "72e93f2ac7e8f66764fbb564a6e37edc1e3393f4cb7ae62f9263c6305922b81e",
        commit: "452f7912be83a50bda56c659da89cbed5c668abf",
        claim: "The file is smoke of relation-scope routing on the boundary validator. An unrelated insert stays Preserve and a truncate of the named relation is Unsupported. It does not exercise an obligation recorded in m1 through m10.",
        node: "none",
        needles: &["unrelated", "TRUNCATE"],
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

fn git_lines(args: &[&str]) -> Vec<String> {
    String::from_utf8(git_out(Source::repo().root(), args)).expect("git output is utf-8").lines().map(str::trim).filter(|line| !line.is_empty()).map(str::to_string).collect()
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
    let start = plan.find("## m11 ").expect("m11 heading");
    let rest = &plan[start..];
    let end = rest.find("## m12 ").expect("m12 heading");
    let section = &rest[..end];
    let mut paths = Vec::new();
    for token in section.split('`') {
        if token.starts_with("tests/") {
            paths.push(token.to_string());
        }
    }
    assert_eq!(paths.len(), 13, "m11 plan path count");
    paths
}

fn inventory() -> std::collections::BTreeMap<String, (String, String)> {
    let text = Source::repo().read_text(INVENTORY).unwrap();
    let mut out = std::collections::BTreeMap::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with("path") {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert!(cols.len() >= 3, "inventory row {line}");
        out.insert(cols[0].to_string(), (cols[1].to_string(), cols[2].to_string()));
    }
    out
}

fn receipt_rows() -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    assert!(text.contains("The Rust and Python checkers are m10."));
    assert!(text.contains("The source tests are m11."));
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with("| tests/") {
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

#[test]
fn test_m11_source_tests_allocate_no_id() {
    let paths = plan_paths();
    let pins = inventory();
    assert_eq!(pins.len(), 13, "tests inventory");
    let rows = receipt_rows();
    assert_eq!(rows.len(), 13, "m11 receipt must have one row for each test path");
    let expect_paths: BTreeSet<String> = paths.iter().cloned().collect();
    let got_paths: BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got_paths, expect_paths, "m11 receipt paths");
    let prior_text = String::from_utf8(git_out(Source::repo().root(), &["show", &format!("{PRIOR}:dag/derivation_dag.json")])).expect("prior dag");
    let prior = parsed_text(&prior_text, "prior dag");
    let current_text = String::from_utf8(git_out(Source::repo().root(), &["show", &format!("{MILESTONE}:dag/derivation_dag.json")])).expect("milestone dag");
    let current = parsed_text(&current_text, "milestone dag");
    let prior_ids = ids_of(&prior);
    let current_ids = ids_of(&current);
    assert_eq!(current_ids, prior_ids, "m11 allocated a new id");
    let mut seen = BTreeSet::new();
    for row in &rows {
        assert!(seen.insert(row.path.clone()), "duplicate receipt {}", row.path);
        let expect = EXPECT.iter().find(|e| e.path == row.path).unwrap_or_else(|| panic!("no expect for {}", row.path));
        let (sha, commit) = pins.get(&row.path).unwrap_or_else(|| panic!("inventory missing {}", row.path));
        assert_eq!(&row.sha, sha, "{}", row.path);
        assert_eq!(row.sha, expect.sha, "{}", row.path);
        assert_eq!(&row.commit, commit, "{}", row.path);
        assert_eq!(row.commit, expect.commit, "{}", row.path);
        assert_eq!(row.date, "2026-11-16", "{}", row.path);
        assert_eq!(row.claim, expect.claim, "{}", row.path);
        assert_eq!(row.node, expect.node, "{}", row.path);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546", "DER-102", "OWE-3540", "OWE-3541"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        let bytes = blob_at(&row.commit, &row.path);
        assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
        let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
        for needle in expect.needles {
            assert!(src.contains(needle), "{} missing {needle}", row.path);
        }
        assert!(!Source::repo().is_file(&row.path), "Python test was copied into the worktree: {}", row.path);
        if row.node == "none" {
            assert!(!row.claim.contains("OWE-") && !row.claim.contains("DER-"), "{} none claim names an id", row.path);
            assert!(
                row.claim.contains("do not add an id") || row.claim.contains("does not exercise an obligation") || row.claim.contains("not an obligation"),
                "{} none claim lacks a reason",
                row.path
            );
        } else {
            assert!(row.claim.contains("sit on") || row.claim.contains("sits on"), "{}", row.path);
            for id in row.node.split(", ") {
                assert!(prior_ids.contains(id), "{id} on {} is not a node from before this milestone", row.path);
                assert!(row.claim.contains(id), "{} claim misses {id}", row.path);
            }
        }
    }
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.is_empty(), "a Python file was added under the worktree: {added:?}");
    let untracked_py = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked_py.is_empty(), "an untracked Python file is present: {untracked_py:?}");
    let tracked_tests = git_lines(&["ls-files", "--", "tests/*.py"]);
    assert!(tracked_tests.is_empty(), "a Python test is tracked: {tracked_tests:?}");
    let changed = changed_paths();
    let allowed: BTreeSet<String> = ALLOWED.iter().map(|p| (*p).to_string()).collect();
    assert_eq!(changed, allowed, "m11 changed a path outside the test receipt");
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in [
        "adds no node",
        "no ledger row",
        BASE,
        "smoke, import wiring, or a forum check",
        "were not copied",
        "does not run Python",
        "No Lean module is built on this branch.",
        "B-INTAKE",
        "B-GEO",
        "B-PHYS",
        "R1 through R7",
        "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.",
        "None of these receipt rows names them.",
        "no ledger row carries the earlier branch sentence",
        "This note does not copy that token.",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &rows {
        assert!(note.contains(&row.path), "note misses {}", row.path);
        assert!(note.contains(&row.node), "note misses node {} for {}", row.node, row.path);
    }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("Source tests.").nth(1).expect("atlas passage");
    assert!(!section.contains("\n### "), "m11 passage must not open a heading");
    for phrase in ["adds no node", "smoke, import wiring, or a forum check", "No Lean module is built on this branch.", "were not copied", "m11_test_suite.md"] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert!(forbidden_term(section).is_none(), "atlas hits {:?}", forbidden_term(section));
    let toolchain = Source::repo().read_text("lean-toolchain").unwrap();
    assert!(toolchain.contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
}
