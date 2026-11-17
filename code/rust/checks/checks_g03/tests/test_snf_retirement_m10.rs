//! Milestone m10: finite exactness checker.
//! One test function for DER-10050. It runs `checks_g03::bqnf_exactness` on the
//! shared fixtures and cross-checks every witness with an independent i128 sum and an
//! independent potential check. A Python file from this inventory is not copied.

use checks_g03::bqnf_exactness::{check, circulation_of, graph, verify_potential, Graph, Step, Witness};
use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::snf_retirement::{
    assert_clean_doc, assert_clean_prose, atlas_section, blob_at, git_out, in_block, ledger_section, node, parsed, read, receipt_rows,
    source_repo, strings, worktree_git_lines, ReceiptRow, RECEIPT, OUTSIDE_ARCHIVE, UPSTREAM,
};
use checks_g03::source::Source;
use std::collections::{BTreeSet, HashSet};
use std::sync::OnceLock;

const NOTE: &str = "dag/derivations/10_snf_retirement/m10_rust_python_checkers.md";
const TEST_RS: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m10.rs";
const RUST_MODULE: &str = "code/rust/checks/checks_g03/src/bqnf_exactness.rs";
const LIB_HASH: &str = "eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16";
const LIB_COMMIT: &str = "eae17dd09e441288aaea7ace9d5f1c1859abb0ee";
const CHECKER_HASH: &str = "852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6";
const NODE: &str = "DER-10050";
const STATEMENT: &str = "On each shared fixture the finite checker in code/rust/checks/checks_g03/src/bqnf_exactness.rs returns either a potential that an independent arrow check accepts, or a closed sequence of oriented arrow indices whose independent signed sum equals the reported nonzero circulation. A nonzero circulation is not accepted as exact. The fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel arrows, two antiparallel arrows, a one-arrow loop, and a witness whose arrow index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces. It cites nonzero_circulation_rules_out_potential in SnfRetirement.BqnfSlice, recorded as DER-10002, which this node derives from. The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. There is no Lean module for this node. Finite checks do not replace the Lean statements on DER-10000 through DER-10012.";

/// Signed sum of a closed walk in i128, written apart from `circulation_of`.
fn independent_sum(graph: &Graph, steps: &[Step]) -> Result<i128, String> {
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    let mut sum = 0_i128;
    if steps.is_empty() {
        return Err("empty walk".into());
    }
    for step in steps {
        let arrow = graph.arrows.get(step.arrow).ok_or("unknown cycle arrow")?;
        let weight = i128::from(arrow.weight);
        let (src, tgt, signed) = if step.reversed { (arrow.tgt, arrow.src, -weight) } else { (arrow.src, arrow.tgt, weight) };
        if first.is_none() {
            first = Some(src);
        }
        if let Some(previous) = last {
            if previous != src {
                return Err("walk does not chain".into());
            }
        }
        last = Some(tgt);
        sum += signed;
    }
    if first != last {
        return Err("walk is not closed".into());
    }
    Ok(sum)
}

/// Whether a potential matches every arrow weight, in i128.
fn independent_potential(graph: &Graph, potential: &[i64]) -> bool {
    potential.len() == graph.vertex_count
        && graph.arrows.iter().all(|arrow| {
            let diff = i128::from(potential[arrow.tgt]) - i128::from(potential[arrow.src]);
            diff == i128::from(arrow.weight)
        })
}

/// The checker's verdict, after both witnesses pass the independent checks.
fn classified_exact(graph: &Graph) -> Result<bool, String> {
    match check(graph)? {
        Witness::Potential(potential) => {
            verify_potential(graph, &potential)?;
            if !independent_potential(graph, &potential) {
                return Err("potential failed the independent arrow check".into());
            }
            Ok(true)
        }
        Witness::Cycle { steps, circulation } => {
            let recomputed = circulation_of(graph, &steps)?;
            if recomputed != circulation {
                return Err("reported circulation disagrees with the checker sum".into());
            }
            let independent = independent_sum(graph, &steps)?;
            if independent != i128::from(circulation) {
                return Err("reported circulation disagrees with the independent sum".into());
            }
            if circulation == 0 {
                return Err("zero circulation was returned as a cycle".into());
            }
            Ok(false)
        }
    }
}

struct World {
    dag: J,
    spine: J,
    ledger: String,
}

fn world() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    W.get_or_init(|| {
        let w = World { dag: parsed("dag/derivation_dag.json"), spine: parsed("dag/codex_spine.json"), ledger: read("atlas/atlas_claim_ledger.md") };
        check_global(&w);
        w
    })
}

fn expected_rows() -> Vec<(&'static str, &'static str, &'static str, &'static str, &'static str)> {
    vec![
        ("code/python/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/python/replay_bqnf.py", "ef60ceb96001ec4c9917972ca267375b5e7b432af96d4c4ee9ce02fa84865dd9", LIB_COMMIT, "none", "The simulator replay is archived and this repo does not import Python."),
        ("code/python/tests/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/Cargo.lock", "c3333a2c75d5e5f96c64d997bf6ce1f1e0ceed22757e8f3535a99dfbe1f99bdb", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is package metadata."),
        ("code/rust/Cargo.toml", "a7bb5f7777266407ce36bb987cfe9a00d5a769903af5d40a510ab79660486189", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is package metadata."),
        ("code/rust/src/lib.rs", LIB_HASH, LIB_COMMIT, NODE, "The file is the finite integer checker for bqnf.rust_exactness_checker. On a finite directed graph with one integer weight on each arrow it returns a potential or a cycle whose signed weight sum is nonzero. Overflow is a refusal."),
        ("code/rust/tests/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/tests/bqnf_checker.rs", CHECKER_HASH, LIB_COMMIT, NODE, "The file exercises the shared fixtures zero defect, nonzero exact defect, unfilled cycle weights 1, 1, 1, filled triangle weights 1, 0, 0, and a disconnected exact graph, plus parallel arrows, antiparallel arrows, a loop, and a malformed witness."),
        ("code/rust/tests/dag.rs", "a5633e905bf556f2852cf81347da3fd9b74131b84735d0fb311ffa2d25dc01ea", "f5e5da8fb708bfdd1a9168fe776d4ba7e6e4b808", "none", "The file checks source-index integrity: unique ids, acyclicity, status backing, and replay-receipt input hashes. It does not pin the exactness obligation, so the row is none."),
    ]
}

fn check_rows(rows: &[ReceiptRow]) {
    let expect = expected_rows();
    assert_eq!(rows.len(), expect.len(), "code receipt row count");
    for (row, exp) in rows.iter().zip(expect.iter()) {
        assert_eq!(row.path, exp.0);
        assert_eq!(row.sha, exp.1);
        assert_eq!(row.commit, exp.2);
        assert_eq!(row.date, "2026-11-16");
        assert_eq!(row.node, exp.3);
        assert_eq!(row.claim, exp.4);
        assert_clean_doc(&row.path, &row.claim);
    }
    if let Some(repo) = source_repo() {
        for row in rows {
            assert_eq!(sha256_hex(&blob_at(&repo, &row.commit, &row.path)), row.sha, "blob hash {}", row.path);
        }
    }
}

fn check_global(w: &World) {
    let dag = &w.dag;
    let header = read(RECEIPT);
    assert!(header.contains("The Lean boundary-quotient slice is m9."));
    assert!(header.contains("The Rust and Python checkers are m10."));
    check_rows(&receipt_rows("| code/"));
    assert!(read("lean-toolchain").contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
    let mut names: Vec<String> = std::fs::read_dir(Source::repo().path("lean4/SnfRetirement"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, vec!["BqnfSlice.lean".to_string(), "ExternalBqnf.lean".to_string()], "m10 adds no Lean module");
    let mut ids = BTreeSet::new();
    let mut codes = HashSet::new();
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(ids.insert(id.to_string()), "duplicate id {id}");
        assert!(codes.insert(n.g("code").as_str().unwrap_or("").to_string()), "duplicate code in {id}");
    }
    let fresh: Vec<&str> = ids.iter().map(String::as_str).filter(|id| in_block(id, "DER-", 10050, 10059) || in_block(id, "OWE-", 7850, 7869)).collect();
    // DER-10051 through DER-10055 are the m13 nodes of the normal_forms Rust port.
    assert_eq!(fresh, vec![NODE, "DER-10051", "DER-10052", "DER-10053", "DER-10054", "DER-10055"]);
    // The cited theorem, on the node this one derives from.
    let cited = node(dag, "DER-10002");
    assert!(cited.g("statement").as_str().unwrap_or("").contains("nonzero_circulation_rules_out_potential"));
    assert_eq!(cited.g("bucket").as_str(), Some("DERIVED"));
    assert_eq!(cited.g("status_detail").as_str(), Some("LEAN4_AND_RUST_VERIFIED"));
    let rec = parsed("dag/derivations/10_snf_retirement/lean_receipts/bqnf_slice_verification.json");
    assert!(matches!(rec.g("verified"), &J::Bool(true)));
    assert_eq!(rec.g("toolchain").as_str(), Some("leanprover/lean4:v4.33.0"));
    assert_eq!(strings(rec.g("dependencies").g("nonzero_circulation_rules_out_potential")), vec!["propext".to_string(), "Quot.sound".to_string()]);
    let lean = read("lean4/SnfRetirement/BqnfSlice.lean");
    assert!(lean.lines().any(|l| l == "theorem nonzero_circulation_rules_out_potential"));
    // The DAG on main had no DER-10050.
    let base = J::parse(&String::from_utf8(git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:dag/derivation_dag.json")])).unwrap()).expect("base dag");
    assert!(base.g("nodes").items().iter().all(|n| n.g("id").as_str() != Some(NODE)), "{NODE} was on main");

    let added = worktree_git_lines(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py", OUTSIDE_ARCHIVE]);
    assert!(added.is_empty(), "a Python file was added outside atlas/archive/: {added:?}");
    let untracked = worktree_git_lines(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.is_empty(), "an untracked Python file is present: {untracked:?}");
    assert!(!Source::repo().is_file("code/python/replay_bqnf.py"), "inventory Python file was copied");

    let note = read(NOTE);
    for phrase in [
        "B-GEO",
        "R1 through R7",
        "OWE-01",
        NODE,
        "RUST_VERIFIED",
        "DER-10002",
        "nonzero_circulation_rules_out_potential",
        RUST_MODULE,
        "independent i128 sum",
        "does not import Python",
        "bqnf.rust_exactness_checker",
        LIB_HASH,
        CHECKER_HASH,
        UPSTREAM,
        "zero defect",
        "nonzero exact defect",
        "weights 1, 1, 1",
        "weights 1, 0, 0",
        "disconnected exact graph",
    ] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for (path, _, _, _, _) in expected_rows() {
        assert!(note.contains(path), "note misses {path}");
    }
    assert_clean_doc("m10 note", &note);
    let atlas = read("atlas/atlas.md");
    let section = atlas_section(&atlas, "Rust and Python checkers");
    for phrase in [NODE, "B-GEO", "R1 through R7", "OWE-01", "DER-10002", RUST_MODULE, "no Lean module of its own", "does not import Python", "m10_rust_python_checkers.md", "weights 1, 1, 1", "weights 1, 0, 0"] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert_clean_doc("atlas m10 passage", section);
    assert!(read(TEST_RS).contains("fn der_10050_"));
}

fn require_node() {
    let w = world();
    let n = node(&w.dag, NODE);
    assert_eq!(n.g("bucket").as_str(), Some("DERIVED"));
    assert_eq!(n.g("status_detail").as_str(), Some("RUST_VERIFIED"));
    assert_eq!(n.g("layer").as_str(), Some("4_LOCAL_GLOBAL_AND_L1_GEOMETRY"));
    assert_eq!(n.g("code").as_str(), Some("SNF-M10-RUST-EXACTNESS"));
    assert_eq!(n.g("title").as_str(), Some("Finite cochain checker refuses nonzero circulation"));
    assert_eq!(n.g("statement").as_str(), Some(STATEMENT));
    assert_eq!(strings(n.g("research_map_refs")), vec!["INTAKE-2026-11-16".to_string()]);
    assert_eq!(strings(n.g("unpriced_inputs_or_admissions")), vec!["S0_lean_core_host".to_string()]);
    assert!(n.g("defines_admissions").items().is_empty());
    let art = n.g("artifacts");
    assert!(art.g("lean_file").is_null());
    assert!(art.g("lean_module").is_null());
    assert!(art.g("receipt_json").is_null());
    assert!(art.g("lean_theorems").items().is_empty());
    assert_eq!(strings(art.g("rust_checks")), vec![TEST_RS.to_string()]);
    assert_eq!(strings(art.g("rust_modules")), vec![RUST_MODULE.to_string()]);
    let docs = strings(art.g("doc_refs"));
    assert!(docs.contains(&NOTE.to_string()) && docs.contains(&RECEIPT.to_string()));
    assert_clean_prose("DER-10050 title", n.g("title").as_str().unwrap());
    assert_clean_prose("DER-10050 statement", STATEMENT);
    assert_eq!(w.spine.g("assignments").g(NODE).as_str(), Some("B-GEO"));
    let mut links: Vec<(String, String)> = Vec::new();
    for e in w.dag.g("edges").items() {
        let (from, to) = (e.g("from").as_str().unwrap_or(""), e.g("to").as_str().unwrap_or(""));
        if from != NODE && to != NODE {
            continue;
        }
        let note = e.g("note").as_str().unwrap_or("");
        assert_clean_prose(&format!("{from} -> {to} note"), note);
        if from == "OWE-01" {
            assert!(note.contains("does not place the node on rungs R1 through R7"));
        }
        links.push((format!("{from} -> {to}"), e.g("kind").as_str().unwrap_or("").to_string()));
    }
    links.sort();
    assert_eq!(
        links,
        vec![
            ("DER-10002 -> DER-10050".to_string(), "derives".to_string()),
            ("DER-10050 -> DER-10052".to_string(), "derives".to_string()),
            ("OWE-01 -> DER-10050".to_string(), "requires_admission".to_string()),
        ],
        "DER-10050 links"
    );
    let section = ledger_section(&w.ledger, NODE);
    assert!(section.contains(STATEMENT), "ledger misses the statement");
    assert!(section.contains("**DERIVED** · `RUST_VERIFIED` · Obstruction geometry"));
    assert!(section.contains(&format!("- Rust modules: [{RUST_MODULE}](../{RUST_MODULE})")));
    assert_clean_prose("DER-10050 ledger section", section);
}

fn expect_exact(graph: &Graph, potential: &[i64]) {
    let exact = classified_exact(graph).unwrap_or_else(|err| panic!("{err}"));
    assert!(exact, "an exact fixture was not accepted");
    match check(graph).unwrap() {
        Witness::Potential(got) => {
            assert_eq!(got, potential);
            assert!(independent_potential(graph, &got));
        }
        Witness::Cycle { .. } => panic!("exact fixture returned a cycle"),
    }
}

fn expect_obstruction(graph: &Graph, abs_circulation: i64) {
    let exact = classified_exact(graph).unwrap_or_else(|err| panic!("{err}"));
    assert!(!exact, "a nonzero circulation was accepted as exact");
    match check(graph).unwrap() {
        Witness::Cycle { steps, circulation } => {
            assert_ne!(circulation, 0);
            assert_eq!(circulation.abs(), abs_circulation);
            assert_eq!(independent_sum(graph, &steps).unwrap(), i128::from(circulation));
        }
        Witness::Potential(_) => panic!("nonzero circulation accepted as exact"),
    }
}

#[test]
fn der_10050_finite_checker_refuses_nonzero_circulation() {
    require_node();
    expect_exact(&graph(2, &[(0, 1, 0)]), &[0, 0]);
    expect_exact(&graph(2, &[(0, 1, 4)]), &[0, 4]);
    expect_obstruction(&graph(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]), 3);
    expect_obstruction(&graph(3, &[(0, 1, 1), (1, 2, 0), (2, 0, 0)]), 1);
    let disconnected = graph(4, &[(0, 1, 2), (2, 3, 5)]);
    expect_exact(&disconnected, &[0, 2, 0, 5]);
    let mut shifted = vec![0_i64, 2, 0, 5];
    shifted[2] += 7;
    shifted[3] += 7;
    assert!(verify_potential(&disconnected, &shifted).is_ok());
    assert!(independent_potential(&disconnected, &shifted));
    shifted[3] += 1;
    assert!(verify_potential(&disconnected, &shifted).is_err());
    expect_obstruction(&graph(2, &[(0, 1, 2), (0, 1, 3)]), 1);
    expect_obstruction(&graph(2, &[(0, 1, 2), (1, 0, 3)]), 5);
    expect_obstruction(&graph(1, &[(0, 0, 1)]), 1);
    let open = graph(2, &[(0, 1, 1)]);
    assert!(circulation_of(&open, &[Step { arrow: 0, reversed: false }]).is_err());
    assert!(circulation_of(&open, &[Step { arrow: 1, reversed: false }]).is_err());
    assert!(check(&graph(1, &[(0, 2, 1)])).is_err());
    assert!(check(&graph(2, &[(0, 1, i64::MIN)])).is_err());
    assert!(check(&graph(3, &[(0, 1, i64::MAX), (1, 2, 1)])).is_err());
    // Every 3-cycle with small weights: exact exactly when the weights sum to zero.
    for a in -3..=3 {
        for b in -3..=3 {
            for c in -3..=3 {
                let cycle = graph(3, &[(0, 1, a), (1, 2, b), (2, 0, c)]);
                let exact = classified_exact(&cycle).unwrap_or_else(|err| panic!("{a} {b} {c}: {err}"));
                assert_eq!(exact, a + b + c == 0, "{a} {b} {c}");
                if !exact {
                    expect_obstruction(&cycle, (a + b + c).abs());
                }
            }
        }
    }
}
