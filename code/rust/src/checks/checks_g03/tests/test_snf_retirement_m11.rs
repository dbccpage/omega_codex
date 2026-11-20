//! Milestone m11: source tests.
//! Each receipt names the node the test exercises, or none when the
//! test is smoke, import wiring, or a forum check. The test fails when
//! a path lacks a receipt row, when a new id is allocated, or when a
//! Python test from this inventory is copied into the worktree.

use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, atlas_section, blob_at, inventory, parsed, read, receipt_rows, source_repo, strings, worktree_git_lines as git_lines,
    PLAN, RECEIPT, OUTSIDE_ARCHIVE, UPSTREAM,
};
use checks_g03::source::Source;
use std::collections::BTreeSet;

const NOTE: &str = "dag/derivations/10_snf_retirement/m11_test_suite.md";
const CHECK: &str = "code/rust/src/checks/checks_g03/tests/test_snf_retirement_m11.rs";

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

fn ids_of(dag: &checks_g03::pyjson::J) -> BTreeSet<String> {
    dag.g("nodes").items().iter().map(|n| n.g("id").as_str().unwrap_or("").to_string()).collect()
}

fn plan_paths() -> Vec<String> {
    let plan = read(PLAN);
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

#[test]
fn test_m11_source_tests_allocate_no_id() {
    let paths = plan_paths();
    let pins = inventory("tests.tsv");
    assert_eq!(pins.len(), 13, "tests inventory");
    let header = read(RECEIPT);
    assert!(header.contains("The Rust and Python checkers are m10."));
    assert!(header.contains("The source tests are m11."));
    let rows = receipt_rows("| tests/");
    assert_eq!(rows.len(), 13, "m11 receipt must have one row for each test path");
    let expect_paths: BTreeSet<String> = paths.iter().cloned().collect();
    let got_paths: BTreeSet<String> = rows.iter().map(|r| r.path.clone()).collect();
    assert_eq!(got_paths, expect_paths, "m11 receipt paths");
    // m11 allocates no id: no node cites this check or the m11 note, and every id a
    // row names is a live node of an earlier milestone.
    let dag = parsed("dag/derivation_dag.json");
    let ids = ids_of(&dag);
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(!strings(n.g("artifacts").g("rust_checks")).iter().any(|c| c == CHECK), "{id} cites the m11 check");
        assert!(!strings(n.g("artifacts").g("doc_refs")).iter().any(|d| d == NOTE), "{id} cites the m11 note");
    }
    let repo = source_repo();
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
        assert_clean_doc(&row.path, &row.claim);
        for neighbour in ["DER-47", "DER-55", "DER-155", "DER-192", "TFQ-0546", "DER-102", "OWE-3540", "OWE-3541"] {
            assert!(!row.claim.contains(neighbour) && !row.node.contains(neighbour), "{} names {neighbour}", row.path);
        }
        if let Some(repo) = &repo {
            let bytes = blob_at(repo, &row.commit, &row.path);
            assert_eq!(sha256_hex(&bytes), row.sha, "{} hash drifted from the receipt", row.path);
            let src = String::from_utf8(bytes).unwrap_or_else(|_| panic!("{} is not utf-8", row.path));
            for needle in expect.needles {
                assert!(src.contains(needle), "{} missing {needle}", row.path);
            }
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
                assert!(ids.contains(id), "{id} on {} is not a live node", row.path);
                assert!(row.claim.contains(id), "{} claim misses {id}", row.path);
            }
        }
    }
    let added = git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py", OUTSIDE_ARCHIVE]);
    assert!(added.is_empty(), "a Python file was added outside atlas/archive/: {added:?}");
    let untracked_py = git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked_py.is_empty(), "an untracked Python file is present: {untracked_py:?}");
    let tracked_tests = git_lines(&["ls-files", "--", "tests/*.py"]);
    assert!(tracked_tests.is_empty(), "a Python test is tracked: {tracked_tests:?}");
    let ledger = read("atlas/atlas_claim_ledger.md");
    assert!(!ledger.contains("m11_test_suite.md"), "m11 added a ledger row");
    let note = read(NOTE);
    for phrase in [
        "adds no node",
        "no ledger row",
        UPSTREAM,
        "smoke, import wiring, or a forum check",
        "were not copied",
        "does not run Python",
        "B-INTAKE",
        "B-GEO",
        "B-PHYS",
        "R1 through R7",
        "DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours.",
        "None of these receipt rows names them.",
        "This note does not copy that token.",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for row in &rows {
        assert!(note.contains(&row.path), "note misses {}", row.path);
        assert!(note.contains(&row.node), "note misses node {} for {}", row.node, row.path);
    }
    assert_clean_doc("m11 note", &note);
    let atlas = read("atlas/atlas.md");
    let section = atlas_section(&atlas, "Source tests");
    for phrase in ["adds no node", "smoke, import wiring, or a forum check", "This milestone builds no Lean module.", "were not copied", "m11_test_suite.md"] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert_clean_doc("atlas m11 passage", section);
    let toolchain = read("lean-toolchain");
    assert!(toolchain.contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
}
