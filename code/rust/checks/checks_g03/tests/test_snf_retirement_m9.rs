//! Milestone m9: checked boundary-quotient slice.
//! One test function per new node. Each recomputes the integer claim and
//! requires the DAG node, Lean text, and source receipt to carry that claim.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::collections::{BTreeSet, HashSet};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m9_bqnf_slice.md";
const TEST_RS: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m9.rs";
const SLICE_HASH: &str = "2653882e5663d902fcd68909089c3abf7411f6e3b59288024dd70db446c4d341";
const SLICE_COMMIT: &str = "eae17dd09e441288aaea7ace9d5f1c1859abb0ee";
const EXT_HASH: &str = "655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e";
const EXT_COMMIT: &str = "73d3df71801edd9119c75c4ff7b744254c79ec04";
const WORK_SLICE: &str = "lean4/SnfRetirement/BqnfSlice.lean";
const WORK_EXT: &str = "lean4/SnfRetirement/ExternalBqnf.lean";
const SLICE_RECEIPT: &str = "dag/derivations/10_snf_retirement/lean_receipts/bqnf_slice_verification.json";
const EXT_RECEIPT: &str = "dag/derivations/10_snf_retirement/lean_receipts/external_bqnf_verification.json";

struct Row {
    path: String,
    sha: String,
    commit: String,
    date: String,
    claim: String,
    node: String,
}

struct World {
    dag: J,
    spine: J,
}

fn source_repo() -> PathBuf {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is not a git checkout");
        return p;
    }
    let sibling = Source::repo().root().parent().expect("parent").join("simplex-normal-forms");
    assert!(sibling.join(".git").exists(), "pinned source repo is not beside the worktree");
    sibling
}

fn git_out(repo: &std::path::Path, args: &[&str]) -> Vec<u8> {
    let out = Command::new("git").arg("-C").arg(repo).args(args).output().unwrap_or_else(|err| panic!("git could not start: {err}"));
    assert!(out.status.success(), "git {} failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr));
    out.stdout
}

fn git_text(args: &[&str]) -> String {
    String::from_utf8(git_out(Source::repo().root(), args)).expect("git output is utf-8")
}

fn blob_at(commit: &str, path: &str) -> Vec<u8> {
    let spec = format!("{commit}:{path}");
    git_out(&source_repo(), &["cat-file", "blob", &spec])
}

fn world() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    W.get_or_init(|| {
        let dag = J::parse(&Source::repo().read_text("dag/derivation_dag.json").unwrap()).expect("dag json");
        let spine = J::parse(&Source::repo().read_text("dag/codex_spine.json").unwrap()).expect("spine json");
        let rows = receipt_rows();
        check_global(&dag, &spine, &rows);
        World { dag, spine }
    })
}

fn receipt_rows() -> Vec<Row> {
    let text = Source::repo().read_text(RECEIPT).unwrap();
    assert!(text.contains("The atlas reading record is m7."));
    assert!(text.contains("The source derivation corpus and BQNF records are m8."));
    assert!(text.contains("The Lean boundary-quotient slice is m9."));
    let mut rows = Vec::new();
    for line in text.lines() {
        if !line.starts_with("| lean4/") { continue; }
        let cols: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 6, "receipt row needs six columns: {line}");
        rows.push(Row { path: cols[0].to_string(), sha: cols[1].to_string(), commit: cols[2].to_string(), date: cols[3].to_string(), claim: cols[4].to_string(), node: cols[5].to_string() });
    }
    rows
}

fn expected_rows() -> Vec<(&'static str, &'static str, &'static str, &'static str, &'static str)> {
    vec![
        ("lean4/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim and is not registered as a module."),
        ("lean4/lake-manifest.json", "f95b867c6f5e01606e3b044a3cba611dfd8db4a2f7e5898cc1c6a802cd53ac01", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is Lake package metadata with an empty package list. It is not registered as a module. The source package pin is not the worktree pin."),
        ("lean4/lakefile.toml", "b86ecfccb364241535abe3fd5146080520b0718709870c0a8fa4851acd80f5d2", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file names package simplex-normal-forms and default target SimplexNf. It is package metadata and is not registered as a module."),
        ("lean4/lean-toolchain", "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file pins leanprover/lean4:v4.35.0. The worktree pin stays leanprover/lean4:v4.33.0. This file is not registered as a module."),
        ("lean4/SimplexNf.lean", "20afd352500956d1e0c2d9f7a3fdba3b756303e362d5839a9175d3b4704d2a66", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is an import barrel. It states no theorem."),
        ("lean4/SimplexNf/Axioms.lean", "44271aa4feb7e4aac750cf7cbefa6e197bb7e971f630bb4adc1dcf33654ff2bb", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is an axiom census and states no theorem of its own. The names it prints already link to DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, DER-10005, DER-10006, DER-01, OWE-4546, OWE-3387, OWE-3389, OWE-3388, and OWE-4548."),
        ("lean4/SimplexNf/BqnfSlice.lean", SLICE_HASH, SLICE_COMMIT, "DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, DER-10005", "The file states residual_zero_of_exact, circulation_of_coboundary, nonzero_circulation_rules_out_potential, d1_d0_of_declared_face, groupSum_append, insert_agrees_with_recomputed_group_sum, and d1_d0_does_not_determine_group_sum. Those statements are DER-10000, DER-10001, DER-10002, DER-10003, DER-10004, and DER-10005. groupSum_append shares DER-10004 with the insert statement."),
        ("lean4/SimplexNf/ExternalBqnf.lean", EXT_HASH, EXT_COMMIT, "DER-01, DER-10000, DER-10001, DER-10006, OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547, OWE-4548", "distinct_of_witnessed_difference matches irrefl_witness_ne and links to DER-01. DER-102 states pointed initiality, so it is not the node for that separation. exact_repair_vanishes is the residual cancellation on DER-10000. circulation_coboundary_zero is the 3-cycle cancellation on DER-10001. zero_defect_preserves is DER-10006. Circulation invariance and the nonzero-circulation repair obstruction stay on OWE-3387. The (SUM, COUNT) fibre separation and the empty-delete refusal stay on OWE-3388. Scalar-mean histories stay on OWE-3389. d1_d0_cancellation and repair composition, identity, and d1 preservation stay on OWE-4546. The balanced defect with zero circulation that the zero potential does not cancel stays on OWE-4547. The extension route and the retained remainder stay on OWE-4548."),
    ]
}

fn in_block(id: &str, prefix: &str, lo: u32, hi: u32) -> bool {
    id.strip_prefix(prefix).and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (lo..=hi).contains(&n))
}

fn forbidden_id(id: &str) -> bool {
    in_block(id, "DER-", 9161, 9166) || in_block(id, "DER-", 9300, 9699) || in_block(id, "DER-", 9700, 9799) || in_block(id, "OWE-", 3000, 6999)
}

fn strings(v: &J) -> Vec<String> {
    v.items().iter().map(|x| x.as_str().unwrap_or("").to_string()).collect()
}

fn node<'a>(dag: &'a J, id: &str) -> &'a J {
    dag.g("nodes").items().iter().find(|n| n.g("id").as_str() == Some(id)).unwrap_or_else(|| panic!("missing node {id}"))
}

fn check_global(dag: &J, spine: &J, rows: &[Row]) {
    let expect = expected_rows();
    assert_eq!(rows.len(), expect.len(), "lean4 receipt row count");
    for (row, exp) in rows.iter().zip(expect.iter()) {
        assert_eq!(row.path, exp.0);
        assert_eq!(row.sha, exp.1);
        assert_eq!(row.commit, exp.2);
        assert_eq!(row.date, "2026-11-16");
        assert_eq!(row.node, exp.3);
        assert_eq!(row.claim, exp.4);
        assert!(forbidden_term(&row.claim).is_none(), "{} claim hits {:?}", row.path, forbidden_term(&row.claim));
        assert_eq!(sha256_hex(&blob_at(&row.commit, &row.path)), row.sha, "blob hash {}", row.path);
    }
    let toolchain = Source::repo().read_text("lean-toolchain").unwrap();
    assert!(toolchain.contains("leanprover/lean4:v4.33.0"), "worktree pin changed");
    let mut ids = BTreeSet::new();
    let mut codes = HashSet::new();
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(ids.insert(id.to_string()), "duplicate id {id}");
        let code = n.g("code").as_str().unwrap_or("");
        assert!(codes.insert(code.to_string()), "duplicate code {code}");
    }
    let mut fresh: Vec<String> = ids.iter().filter(|id| in_block(id, "DER-", 10000, 10049) || in_block(id, "OWE-", 7800, 7849)).cloned().collect();
    fresh.sort();
    assert_eq!(fresh, vec!["DER-10000", "DER-10001", "DER-10002", "DER-10003", "DER-10004", "DER-10005", "DER-10006"]);
    let base = J::parse(&String::from_utf8(git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:dag/derivation_dag.json")])).unwrap()).expect("base dag");
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        if !forbidden_id(id) { continue; }
        let old = node(&base, id);
        assert_eq!(n.g("statement").as_str(), old.g("statement").as_str(), "{id} statement changed");
        assert_eq!(n.g("title").as_str(), old.g("title").as_str(), "{id} title changed");
        assert_eq!(n.g("bucket").as_str(), old.g("bucket").as_str(), "{id} bucket changed");
        assert_eq!(n.g("code").as_str(), old.g("code").as_str(), "{id} code changed");
    }
    for (id, phrase) in [
        ("OWE-3387", "circulation_invariant_under_repairs"),
        ("OWE-3388", "empty_sum_count_delete_is_refused"),
        ("OWE-3389", "report_insufficiency_scalar_mean"),
        ("OWE-4546", "repair_preserves_d1"),
        ("OWE-4547", "zero_potential_does_not_cancel_balanced_defect"),
        ("OWE-4548", "unextended_obstruction_retains_remainder"),
    ] {
        let n = node(dag, id);
        assert_eq!(n.g("bucket").as_str(), Some("OWED"));
        assert!(n.g("artifacts").g("lean_file").is_null(), "{id} gained a lean file");
        assert!(n.g("statement").as_str().unwrap_or("").contains(phrase), "{id} statement lost {phrase}");
        assert_eq!(n.g("statement").as_str(), node(&base, id).g("statement").as_str(), "{id} statement changed");
    }
    let added = git_text(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.trim().is_empty(), "a Python file was added: {added}");
    let untracked = git_text(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.trim().is_empty(), "an untracked Python file is present: {untracked}");
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in ["B-GEO", "R1 through R7", "OWE-01", "not copied in bulk", "were not edited", "DER-102 states pointed initiality", "links to DER-01", "irrefl_witness_ne", "leanprover/lean4:v4.33.0", "leanprover/lean4:v4.35.0", SENTENCE, "zero_defect_preserves depends on no axioms"] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for (path, _, _, _, _) in expected_rows() { assert!(note.contains(path), "note misses {path}"); }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("### Lean BQNF slice").nth(1).expect("atlas passage");
    assert!(!section.contains("\n### "), "m9 atlas passage must be the last heading added here");
    for phrase in ["DER-10000", "DER-10001", "DER-10002", "DER-10003", "DER-10004", "DER-10005", "DER-10006", "B-GEO", "R1 through R7", "OWE-01", "OWE-3387", "OWE-3388", "OWE-3389", "OWE-4546", "OWE-4547", "OWE-4548", "DER-01", "DER-102", "pointed initiality", SENTENCE, "m9_bqnf_slice.md"] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert!(forbidden_term(section).is_none(), "atlas hits {:?}", forbidden_term(section));
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    for id in ["der-10000", "der-10001", "der-10002", "der-10003", "der-10004", "der-10005", "der-10006"] {
        assert!(ledger.contains(&format!("<a id=\"{id}\"></a>")), "ledger misses {id}");
    }
    let test_src = Source::repo().read_text(TEST_RS).unwrap();
    for id in ["der_10000_", "der_10001_", "der_10002_", "der_10003_", "der_10004_", "der_10005_", "der_10006_"] {
        assert!(test_src.contains(&format!("fn {id}")), "missing test {id}");
    }
    let _ = spine;
}

fn require_node(id: &str, theorems: &[&str], lean_file: &str, module: &str, receipt: &str, source_hash: &str) {
    let w = world();
    let n = node(&w.dag, id);
    assert_eq!(n.g("bucket").as_str(), Some("DERIVED"));
    assert_eq!(n.g("status_detail").as_str(), Some("LEAN4_AND_RUST_VERIFIED"));
    assert_eq!(n.g("layer").as_str(), Some("4_LOCAL_GLOBAL_AND_L1_GEOMETRY"));
    assert_eq!(strings(n.g("research_map_refs")), vec!["INTAKE-2026-11-16".to_string()]);
    assert_eq!(strings(n.g("unpriced_inputs_or_admissions")), vec!["S0_lean_core_host".to_string()]);
    assert!(n.g("defines_admissions").items().is_empty(), "{id} must not declare admissions");
    let art = n.g("artifacts");
    assert_eq!(art.g("lean_file").as_str(), Some(lean_file));
    assert_eq!(art.g("lean_module").as_str(), Some(module));
    assert_eq!(art.g("receipt_json").as_str(), Some(receipt));
    assert_eq!(strings(art.g("lean_theorems")), theorems.iter().map(|s| (*s).to_string()).collect::<Vec<_>>());
    assert_eq!(strings(art.g("rust_checks")), vec![TEST_RS.to_string()]);
    let docs = strings(art.g("doc_refs"));
    assert!(docs.contains(&NOTE.to_string()) && docs.contains(&RECEIPT.to_string()));
    let title = n.g("title").as_str().unwrap_or("");
    let statement = n.g("statement").as_str().unwrap_or("");
    assert!(forbidden_term(title).is_none(), "{id} title hits {:?}", forbidden_term(title));
    assert!(forbidden_term(statement).is_none(), "{id} statement hits {:?}", forbidden_term(statement));
    assert!(statement.contains(SENTENCE), "{id} misses the branch sentence");
    assert!(statement.contains(source_hash), "{id} does not bind the source hash");
    for thm in theorems { assert!(statement.contains(thm), "{id} statement misses {thm}"); }
    assert_eq!(w.spine.g("assignments").g(id).as_str(), Some("B-GEO"), "{id} is not on B-GEO");
    let incoming: Vec<&J> = w.dag.g("edges").items().iter().filter(|e| e.g("to").as_str() == Some(id)).collect();
    assert_eq!(incoming.len(), 1, "{id} incoming edge count");
    assert_eq!(incoming[0].g("from").as_str(), Some("OWE-01"));
    assert_eq!(incoming[0].g("kind").as_str(), Some("requires_admission"));
    let note = incoming[0].g("note").as_str().unwrap_or("");
    assert!(note.contains("does not place the node on rungs R1 through R7"));
    assert!(forbidden_term(note).is_none(), "{id} edge note hits {:?}", forbidden_term(note));
    assert!(w.dag.g("edges").items().iter().all(|e| e.g("from").as_str() != Some(id)), "{id} has an outgoing edge");
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(ledger.contains(statement), "ledger misses the {id} statement");
    assert!(ledger.contains("**DERIVED** · `LEAN4_AND_RUST_VERIFIED` · Obstruction geometry"));
    let rec = J::parse(&Source::repo().read_text(receipt).unwrap()).expect(receipt);
    assert!(matches!(rec.g("verified"), &J::Bool(true)));
    assert_eq!(rec.g("toolchain").as_str(), Some("leanprover/lean4:v4.33.0"));
    assert_eq!(rec.g("source").as_str(), Some(lean_file));
    let bytes = Source::repo().read(lean_file).unwrap();
    assert_eq!(rec.g("source_sha256").as_str(), Some(sha256_hex(&bytes).as_str()));
    for thm in theorems {
        assert!(rec.g("dependencies").get(thm).is_some(), "{id} receipt misses {thm}");
        let axioms = strings(rec.g("dependencies").g(thm));
        for ax in &axioms {
            assert!(ax == "propext" || ax == "Quot.sound", "{id} {thm} has axiom {ax}");
        }
    }
    let lean = Source::repo().read_text(lean_file).unwrap();
    for thm in theorems {
        assert!(lean.lines().any(|line| line.starts_with(&format!("theorem {thm}")) || line.starts_with(&format!("theorem {thm} "))), "{lean_file} misses theorem {thm}");
    }
}

fn diff(x: i128, y: i128) -> i128 { x.checked_sub(y).expect("diff overflow") }
fn add(x: i128, y: i128) -> i128 { x.checked_add(y).expect("add overflow") }

fn coboundary_circulation(a: i128, b: i128, c: i128) -> i128 {
    add(add(diff(b, a), diff(c, b)), diff(a, c))
}

fn residual(omega: i128, tgt: i128, src: i128) -> i128 { diff(omega, diff(tgt, src)) }

fn group_sum(rows: &[(&str, i128)], region: &str) -> i128 {
    rows.iter().fold(0i128, |acc, (label, amount)| if *label == region { add(acc, *amount) } else { acc })
}

fn route(has_defect: bool, circ: i128, has_extension: bool) -> &'static str {
    if !has_defect { "Preserve" } else if circ == 0 { "UnresolvedResidual" } else if has_extension { "ExtendedRegime" } else { "RetainRemainder" }
}

#[test]
fn der_10000_residual_zero_of_exact() {
    require_node("DER-10000", &["residual_zero_of_exact"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let n = node(&world().dag, "DER-10000");
    assert!(n.g("statement").as_str().unwrap().contains(SLICE_COMMIT));
    assert!(n.g("statement").as_str().unwrap().contains("exact_repair_vanishes"));
    assert!(n.g("statement").as_str().unwrap().contains("OWE-4546"));
    for tgt in -12..=12 {
        for src in -12..=12 {
            let t = tgt as i128;
            let s = src as i128;
            assert_eq!(residual(diff(t, s), t, s), 0, "coboundary residual at {t},{s}");
        }
    }
    assert_ne!(residual(0, 4, 1), 0);
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("residual α (d0 α) e = 0"));
    let rec = J::parse(&Source::repo().read_text(SLICE_RECEIPT).unwrap()).unwrap();
    assert_eq!(strings(rec.g("dependencies").g("residual_zero_of_exact")), vec!["propext".to_string()]);
}

#[test]
fn der_10001_circulation_of_coboundary() {
    require_node("DER-10001", &["circulation_of_coboundary"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let statement = node(&world().dag, "DER-10001").g("statement").as_str().unwrap();
    assert!(statement.contains("circulation_coboundary_zero") && statement.contains("OWE-3387") && statement.contains(SLICE_COMMIT));
    for a in -6..=6 {
        for b in -6..=6 {
            for c in -6..=6 {
                assert_eq!(coboundary_circulation(a as i128, b as i128, c as i128), 0);
            }
        }
    }
    assert_eq!(coboundary_circulation(1_000_000_000_000, -2_000_000_000_000, 3_000_000_000_000), 0);
    assert_ne!(add(add(1, 1), 1), 0);
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("theorem circulation_of_coboundary"));
    assert!(lean.contains("circulation (d0 α) = 0"));
}

#[test]
fn der_10002_nonzero_circulation_rules_out_potential() {
    require_node("DER-10002", &["nonzero_circulation_rules_out_potential"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let statement = node(&world().dag, "DER-10002").g("statement").as_str().unwrap();
    assert!(statement.contains("no vertex potential") && statement.contains("OWE-3387"));
    let ab = 1i128;
    let bc = 1i128;
    let ca = 1i128;
    assert_ne!(add(add(ab, bc), ca), 0);
    for a in -8..=8 {
        for b in -8..=8 {
            for c in -8..=8 {
                let (a, b, c) = (a as i128, b as i128, c as i128);
                let repairs = diff(b, a) == ab && diff(c, b) == bc && diff(a, c) == ca;
                assert!(!repairs, "a potential in the box repaired circulation 3");
                assert_eq!(coboundary_circulation(a, b, c), 0);
            }
        }
    }
    assert_eq!(residual(diff(5, 2), 5, 2), 0);
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("circulation ω ≠ 0"));
    assert!(lean.contains("¬ (∀ e : Edge V3, residual α ω e = 0)"));
}

#[test]
fn der_10003_d1_d0_of_declared_face() {
    require_node("DER-10003", &["d1_d0_of_declared_face"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let statement = node(&world().dag, "DER-10003").g("statement").as_str().unwrap();
    assert!(statement.contains("d1 composed with d0 is zero") && statement.contains("OWE-4546"));
    for p0 in -5..=5 {
        for p1 in -5..=5 {
            for p2 in -5..=5 {
                let (p0, p1, p2) = (p0 as i128, p1 as i128, p2 as i128);
                let closed = add(add(diff(p1, p0), diff(p2, p1)), diff(p0, p2));
                assert_eq!(closed, 0);
            }
        }
    }
    let open = add(add(diff(4, 1), diff(9, 4)), diff(4, 9));
    assert_eq!(open, diff(4, 1));
    assert_ne!(open, 0);
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("d1 (d0 α) t = 0"));
    assert!(lean.contains("t.e01.tgt = t.e12.src"));
}

#[test]
fn der_10004_insert_agrees_with_recomputed_group_sum() {
    require_node("DER-10004", &["groupSum_append", "insert_agrees_with_recomputed_group_sum"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let statement = node(&world().dag, "DER-10004").g("statement").as_str().unwrap();
    assert!(statement.contains("do not use d1 or d0") && statement.contains("OWE-3388"));
    let xs = vec![("North", 2i128), ("South", 5), ("North", -1)];
    let ys = vec![("North", 7i128), ("East", 1)];
    let mut both = xs.clone();
    both.extend_from_slice(&ys);
    for region in ["North", "South", "East", "West"] {
        assert_eq!(group_sum(&both, region), add(group_sum(&xs, region), group_sum(&ys, region)));
        let amount = 11i128;
        let mut inserted = xs.clone();
        inserted.push((region, amount));
        assert_eq!(group_sum(&inserted, region), add(group_sum(&xs, region), amount));
    }
    assert_eq!(group_sum(&[], "North"), 0);
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("groupSum (xs ++ ys) region = groupSum xs region + groupSum ys region"));
    assert!(lean.contains("groupSum rows region + amount"));
    let rec = J::parse(&Source::repo().read_text(SLICE_RECEIPT).unwrap()).unwrap();
    assert_eq!(strings(rec.g("dependencies").g("groupSum_append")), vec!["propext".to_string()]);
    assert_eq!(strings(rec.g("dependencies").g("insert_agrees_with_recomputed_group_sum")), vec!["propext".to_string()]);
}

#[test]
fn der_10005_d1_d0_does_not_determine_group_sum() {
    require_node("DER-10005", &["d1_d0_does_not_determine_group_sum"], WORK_SLICE, "SnfRetirement.BqnfSlice", SLICE_RECEIPT, SLICE_HASH);
    let statement = node(&world().dag, "DER-10005").g("statement").as_str().unwrap();
    assert!(statement.contains("North") && statement.contains("Face nilpotence does not determine the grouped sum."));
    let closed = add(add(diff(-3, 8), diff(5, -3)), diff(8, 5));
    assert_eq!(closed, 0);
    assert_eq!(group_sum(&[("North", 0)], "North"), 0);
    assert_eq!(group_sum(&[("North", 1)], "North"), 1);
    assert_ne!(group_sum(&[("North", 0)], "North"), group_sum(&[("North", 1)], "North"));
    let lean = Source::repo().read_text(WORK_SLICE).unwrap();
    assert!(lean.contains("groupSum [(\"North\", 0)] \"North\" ≠ groupSum [(\"North\", 1)] \"North\""));
}

#[test]
fn der_10006_zero_defect_preserves() {
    require_node("DER-10006", &["zero_defect_preserves"], WORK_EXT, "SnfRetirement.ExternalBqnf", EXT_RECEIPT, EXT_HASH);
    let statement = node(&world().dag, "DER-10006").g("statement").as_str().unwrap();
    assert!(statement.contains(EXT_COMMIT) && statement.contains("OWE-4547") && statement.contains("OWE-4548"));
    assert!(statement.contains("route_transition false 0 false = Preserve"));
    assert_eq!(route(false, 0, false), "Preserve");
    assert_eq!(route(false, 4, true), "Preserve");
    assert_eq!(route(true, 0, false), "UnresolvedResidual");
    assert_eq!(route(true, 3, true), "ExtendedRegime");
    assert_eq!(route(true, 3, false), "RetainRemainder");
    let lean = Source::repo().read_text(WORK_EXT).unwrap();
    assert!(lean.contains("route_transition false 0 false = BQNFReturnRoute.Preserve"));
    assert!(lean.contains("if !hasDefect then"));
    assert!(lean.contains(".Preserve"));
    let rec = J::parse(&Source::repo().read_text(EXT_RECEIPT).unwrap()).unwrap();
    assert!(rec.g("dependencies").g("zero_defect_preserves").items().is_empty());
}
