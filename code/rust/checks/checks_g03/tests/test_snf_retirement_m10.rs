//! Milestone m10: finite exactness checker.
//! One test function for DER-10050. The checker refuses a nonzero circulation
//! as exact. A Python file from this inventory is not copied into the worktree.

use checks_g03::pyjson::J;
use checks_g03::sha256_hex;
use checks_g03::source::Source;
use checks_g03::textscan::forbidden_term;
use std::collections::{BTreeSet, HashSet, VecDeque};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

const BASE: &str = "b5b912bc70c2239dc96226c8404f0730475d2ff4";
const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
const SENTENCE: &str = "A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";
const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
const NOTE: &str = "dag/derivations/10_snf_retirement/m10_rust_python_checkers.md";
const TEST_RS: &str = "code/rust/checks/checks_g03/tests/test_snf_retirement_m10.rs";
const LIB_HASH: &str = "eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16";
const LIB_COMMIT: &str = "eae17dd09e441288aaea7ace9d5f1c1859abb0ee";
const CHECKER_HASH: &str = "852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6";
const ID: &str = "DER-10050";
const STATEMENT: &str = "On each shared fixture the finite checker returns either a potential that an independent edge check accepts, or a closed sequence of oriented edge indices whose independent signed sum equals the reported nonzero circulation. A nonzero circulation is not accepted as exact. The fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. The disconnected fixture keeps an independent additive constant on the second component. Targeted rows also cover two parallel edges, two antiparallel edges, a one-edge loop, and a witness whose edge index or endpoint is outside the graph. Overflow is a refusal, not a wrapped value. The checker does not read faces. It cites nonzero_circulation_rules_out_potential in SnfRetirement.BqnfSlice, recorded as DER-10002. The source file code/rust/src/lib.rs at commit eae17dd09e441288aaea7ace9d5f1c1859abb0ee has sha256 eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16. The source file code/rust/tests/bqnf_checker.rs at that commit has sha256 852b8352ee5ce76680213da64d90d85a2fe3d878f2fbf4ac594dc548bad0fdf6. No new Lean module is added. Finite checks do not replace the Lean statements on DER-10000 through DER-10006. A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Step {
    edge: usize,
    reversed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Edge {
    src: usize,
    tgt: usize,
    weight: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Graph {
    vertex_count: usize,
    edges: Vec<Edge>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Witness {
    Potential(Vec<i64>),
    Cycle { steps: Vec<Step>, circulation: i64 },
}

fn graph(n: usize, edges: &[(usize, usize, i64)]) -> Graph {
    Graph {
        vertex_count: n,
        edges: edges.iter().map(|&(src, tgt, weight)| Edge { src, tgt, weight }).collect(),
    }
}

fn check(graph: &Graph) -> Result<Witness, String> {
    let n = graph.vertex_count;
    let mut potential = vec![0_i64; n];
    let mut seen = vec![false; n];
    let mut adj: Vec<Vec<(usize, i64, Step)>> = vec![Vec::new(); n];
    for (index, edge) in graph.edges.iter().enumerate() {
        if edge.src >= n || edge.tgt >= n {
            return Err("edge endpoint is outside the vertex set".into());
        }
        let backward = edge.weight.checked_neg().ok_or("i64 overflow while reversing an edge")?;
        let forward = Step { edge: index, reversed: false };
        adj[edge.src].push((edge.tgt, edge.weight, forward));
        adj[edge.tgt].push((edge.src, backward, Step { edge: index, reversed: true }));
    }
    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        potential[root] = 0;
        let mut parent: Vec<Option<(usize, Step)>> = vec![None; n];
        let mut queue = VecDeque::new();
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            for &(v, weight, step) in &adj[u] {
                let expected = potential[u].checked_add(weight).ok_or("i64 overflow while assigning a potential")?;
                if !seen[v] {
                    seen[v] = true;
                    potential[v] = expected;
                    parent[v] = Some((u, step));
                    queue.push_back(v);
                } else if potential[v] != expected {
                    let mut steps = close_cycle(u, v, &parent)?;
                    steps.push(Step { edge: step.edge, reversed: !step.reversed });
                    let circulation = circulation_of(graph, &steps)?;
                    if circulation == 0 {
                        return Err("potential conflict closed with circulation zero".into());
                    }
                    return Ok(Witness::Cycle { steps, circulation });
                }
            }
        }
    }
    verify_potential(graph, &potential)?;
    Ok(Witness::Potential(potential))
}

fn verify_potential(graph: &Graph, potential: &[i64]) -> Result<(), String> {
    if potential.len() != graph.vertex_count {
        return Err("potential length does not match the vertex set".into());
    }
    for edge in &graph.edges {
        let src = *potential.get(edge.src).ok_or("edge source is outside the vertex set")?;
        let tgt = *potential.get(edge.tgt).ok_or("edge target is outside the vertex set")?;
        let diff = tgt.checked_sub(src).ok_or("i64 overflow while checking a potential")?;
        if diff != edge.weight {
            return Err("potential difference does not match the edge weight".into());
        }
    }
    Ok(())
}

fn circulation_of(graph: &Graph, steps: &[Step]) -> Result<i64, String> {
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    let mut sum = 0_i64;
    for step in steps {
        let edge = graph.edges.get(step.edge).ok_or("unknown cycle edge")?;
        if edge.src >= graph.vertex_count || edge.tgt >= graph.vertex_count {
            return Err("cycle edge endpoint is outside the vertex set".into());
        }
        let (src, tgt, weight) = if step.reversed {
            let weight = edge.weight.checked_neg().ok_or("i64 overflow while reversing an edge")?;
            (edge.tgt, edge.src, weight)
        } else {
            (edge.src, edge.tgt, edge.weight)
        };
        if first.is_none() {
            first = Some(src);
        }
        if let Some(previous) = last {
            if previous != src {
                return Err("cycle edges must chain head to tail".into());
            }
        }
        last = Some(tgt);
        sum = sum.checked_add(weight).ok_or("i64 overflow while summing a cycle")?;
    }
    if first.is_none() || first != last {
        return Err("a cycle must be nonempty and closed".into());
    }
    Ok(sum)
}

fn path_to_root(start: usize, parent: &[Option<(usize, Step)>]) -> Vec<usize> {
    let mut path = vec![start];
    let mut current = start;
    while let Some((next, _)) = parent[current] {
        path.push(next);
        current = next;
    }
    path
}

fn close_cycle(u: usize, v: usize, parent: &[Option<(usize, Step)>]) -> Result<Vec<Step>, String> {
    let path_u = path_to_root(u, parent);
    let path_v = path_to_root(v, parent);
    let mut i = path_u.len();
    let mut j = path_v.len();
    while i > 0 && j > 0 && path_u[i - 1] == path_v[j - 1] {
        i -= 1;
        j -= 1;
    }
    if i == path_u.len() || j == path_v.len() {
        return Err("conflict vertices do not share a root".into());
    }
    let mut steps = Vec::new();
    for vertex in &path_u[..i] {
        let step = parent[*vertex].ok_or("missing parent step")?.1;
        steps.push(Step { edge: step.edge, reversed: !step.reversed });
    }
    let mut down = Vec::new();
    for vertex in &path_v[..j] {
        down.push(parent[*vertex].ok_or("missing parent step")?.1);
    }
    down.reverse();
    steps.extend(down);
    Ok(steps)
}

fn independent_sum(graph: &Graph, steps: &[Step]) -> Result<i128, String> {
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    let mut sum = 0_i128;
    if steps.is_empty() {
        return Err("empty walk".into());
    }
    for step in steps {
        let edge = graph.edges.get(step.edge).ok_or("unknown cycle edge")?;
        let weight = i128::from(edge.weight);
        let (src, tgt, signed) = if step.reversed { (edge.tgt, edge.src, -weight) } else { (edge.src, edge.tgt, weight) };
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

fn independent_potential(graph: &Graph, potential: &[i64]) -> bool {
    potential.len() == graph.vertex_count
        && graph.edges.iter().all(|edge| {
            let diff = i128::from(potential[edge.tgt]) - i128::from(potential[edge.src]);
            diff == i128::from(edge.weight)
        })
}

fn classified_exact(graph: &Graph) -> Result<bool, String> {
    match check(graph)? {
        Witness::Potential(potential) => {
            verify_potential(graph, &potential)?;
            if !independent_potential(graph, &potential) {
                return Err("potential failed the independent edge check".into());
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
    assert!(text.contains("The Lean boundary-quotient slice is m9."));
    assert!(text.contains("The Rust and Python checkers are m10."));
    let mut rows = Vec::new();
    for line in text.lines() {
        if !(line.starts_with("| code/python/") || line.starts_with("| code/rust/")) {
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

fn expected_rows() -> Vec<(&'static str, &'static str, &'static str, &'static str, &'static str)> {
    vec![
        ("code/python/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/python/replay_bqnf.py", "ef60ceb96001ec4c9917972ca267375b5e7b432af96d4c4ee9ce02fa84865dd9", LIB_COMMIT, "none", "The simulator replay is archived and this repo does not import Python."),
        ("code/python/tests/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/Cargo.lock", "c3333a2c75d5e5f96c64d997bf6ce1f1e0ceed22757e8f3535a99dfbe1f99bdb", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is package metadata."),
        ("code/rust/Cargo.toml", "a7bb5f7777266407ce36bb987cfe9a00d5a769903af5d40a510ab79660486189", "73d3df71801edd9119c75c4ff7b744254c79ec04", "none", "The file is package metadata."),
        ("code/rust/src/lib.rs", LIB_HASH, LIB_COMMIT, ID, "The file is the finite integer checker for bqnf.rust_exactness_checker. On a finite directed graph with one integer weight on each edge it returns a potential or a cycle whose signed weight sum is nonzero. Overflow is a refusal."),
        ("code/rust/tests/.gitkeep", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "32d2ab73d0218d746fb4496922ae26008243c9e8", "none", "The file is empty. It holds no claim."),
        ("code/rust/tests/bqnf_checker.rs", CHECKER_HASH, LIB_COMMIT, ID, "The file exercises the shared fixtures zero defect, nonzero exact defect, unfilled cycle weights 1, 1, 1, filled triangle weights 1, 0, 0, and a disconnected exact graph, plus parallel edges, antiparallel edges, a loop, and a malformed witness."),
        ("code/rust/tests/dag.rs", "a5633e905bf556f2852cf81347da3fd9b74131b84735d0fb311ffa2d25dc01ea", "f5e5da8fb708bfdd1a9168fe776d4ba7e6e4b808", "none", "The file checks source-index integrity: unique ids, acyclicity, status backing, and replay-receipt input hashes. It does not pin the exactness obligation, so the row is none."),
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
    assert_eq!(rows.len(), expect.len(), "code receipt row count");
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
    let mut names: Vec<String> = std::fs::read_dir(Source::repo().root().join("lean4/SnfRetirement")).unwrap().map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned()).collect();
    names.sort();
    assert_eq!(names, vec!["BqnfSlice.lean".to_string(), "ExternalBqnf.lean".to_string()]);
    let mut ids = BTreeSet::new();
    let mut codes = HashSet::new();
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        assert!(ids.insert(id.to_string()), "duplicate id {id}");
        let code = n.g("code").as_str().unwrap_or("");
        assert!(codes.insert(code.to_string()), "duplicate code {code}");
    }
    let mut fresh: Vec<String> = ids.iter().filter(|id| in_block(id, "DER-", 10050, 10059) || in_block(id, "OWE-", 7850, 7869)).cloned().collect();
    fresh.sort();
    assert_eq!(fresh, vec![ID.to_string()]);
    let base = J::parse(&String::from_utf8(git_out(Source::repo().root(), &["show", &format!("{UPSTREAM}:dag/derivation_dag.json")])).unwrap()).expect("base dag");
    for n in dag.g("nodes").items() {
        let id = n.g("id").as_str().unwrap_or("");
        if !forbidden_id(id) {
            continue;
        }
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
        assert!(n.g("statement").as_str().unwrap_or("").contains(phrase), "{id} statement lost {phrase}");
        assert_eq!(n.g("statement").as_str(), node(&base, id).g("statement").as_str(), "{id} statement changed");
    }
    let cited = node(dag, "DER-10002");
    assert!(cited.g("statement").as_str().unwrap_or("").contains("nonzero_circulation_rules_out_potential"));
    assert_eq!(cited.g("bucket").as_str(), Some("DERIVED"));
    assert_eq!(cited.g("status_detail").as_str(), Some("LEAN4_AND_RUST_VERIFIED"));
    let added = git_text(&["diff", "--name-only", "--diff-filter=A", UPSTREAM, "--", "*.py"]);
    assert!(added.trim().is_empty(), "a Python file was added: {added}");
    let untracked = git_text(&["ls-files", "--others", "--exclude-standard", "--", "*.py"]);
    assert!(untracked.trim().is_empty(), "an untracked Python file is present: {untracked}");
    assert!(!Source::repo().is_file("code/python/replay_bqnf.py"), "inventory Python file was copied");
    let note = Source::repo().read_text(NOTE).unwrap();
    for phrase in ["B-GEO", "R1 through R7", "OWE-01", "DER-10050", "DER-10002", "nonzero_circulation_rules_out_potential", "propext", "Quot.sound", "No new Lean module", "does not import Python", "bqnf.rust_exactness_checker", LIB_HASH, CHECKER_HASH, SENTENCE, "zero defect", "nonzero exact defect", "weights 1, 1, 1", "weights 1, 0, 0", "disconnected exact graph"] {
        assert!(note.contains(phrase), "note misses {phrase}");
    }
    for (path, _, _, _, _) in expected_rows() {
        assert!(note.contains(path), "note misses {path}");
    }
    assert!(forbidden_term(&note).is_none(), "note hits {:?}", forbidden_term(&note));
    let atlas = Source::repo().read_text("atlas/atlas.md").unwrap();
    let section = atlas.split("Rust and Python checkers.").nth(1).expect("atlas passage");
    assert!(!section.contains("\n### "), "m10 passage must not open another heading after the m9 section");
    for phrase in ["DER-10050", "B-GEO", "R1 through R7", "OWE-01", "DER-10002", "No new Lean module", "does not import Python", SENTENCE, "m10_rust_python_checkers.md", "weights 1, 1, 1", "weights 1, 0, 0"] {
        assert!(section.contains(phrase), "atlas misses {phrase}");
    }
    assert!(forbidden_term(section).is_none(), "atlas hits {:?}", forbidden_term(section));
    let ledger = Source::repo().read_text("atlas/atlas_claim_ledger.md").unwrap();
    assert!(ledger.contains("<a id=\"der-10050\"></a>"), "ledger misses der-10050");
    assert!(ledger.contains(STATEMENT), "ledger misses the statement");
    assert!(ledger.contains("**DERIVED** · `LEAN4_AND_RUST_VERIFIED` · Obstruction geometry"));
    let test_src = Source::repo().read_text(TEST_RS).unwrap();
    assert!(test_src.contains("fn der_10050_"));
    let _ = spine;
}

fn require_node() {
    let w = world();
    let n = node(&w.dag, ID);
    assert_eq!(n.g("bucket").as_str(), Some("DERIVED"));
    assert_eq!(n.g("status_detail").as_str(), Some("LEAN4_AND_RUST_VERIFIED"));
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
    let docs = strings(art.g("doc_refs"));
    assert!(docs.contains(&NOTE.to_string()) && docs.contains(&RECEIPT.to_string()));
    assert!(forbidden_term(n.g("title").as_str().unwrap()).is_none());
    assert!(forbidden_term(STATEMENT).is_none());
    assert_eq!(w.spine.g("assignments").g(ID).as_str(), Some("B-GEO"));
    let incoming: Vec<&J> = w.dag.g("edges").items().iter().filter(|e| e.g("to").as_str() == Some(ID)).collect();
    assert_eq!(incoming.len(), 1, "incoming edge count");
    assert_eq!(incoming[0].g("from").as_str(), Some("OWE-01"));
    assert_eq!(incoming[0].g("kind").as_str(), Some("requires_admission"));
    let edge_note = incoming[0].g("note").as_str().unwrap_or("");
    assert!(edge_note.contains("does not place the node on rungs R1 through R7"));
    assert!(forbidden_term(edge_note).is_none(), "edge note hits {:?}", forbidden_term(edge_note));
    assert!(w.dag.g("edges").items().iter().all(|e| e.g("from").as_str() != Some(ID)), "outgoing edge");
    let rec = J::parse(&Source::repo().read_text("dag/derivations/10_snf_retirement/lean_receipts/bqnf_slice_verification.json").unwrap()).unwrap();
    assert!(matches!(rec.g("verified"), &J::Bool(true)));
    assert_eq!(rec.g("toolchain").as_str(), Some("leanprover/lean4:v4.33.0"));
    assert_eq!(strings(rec.g("dependencies").g("nonzero_circulation_rules_out_potential")), vec!["propext".to_string(), "Quot.sound".to_string()]);
    let lean = Source::repo().read_text("lean4/SnfRetirement/BqnfSlice.lean").unwrap();
    assert!(lean.contains("theorem nonzero_circulation_rules_out_potential"));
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
    assert!(circulation_of(&open, &[Step { edge: 0, reversed: false }]).is_err());
    assert!(circulation_of(&open, &[Step { edge: 1, reversed: false }]).is_err());
    assert!(check(&graph(1, &[(0, 2, 1)])).is_err());
    assert!(check(&graph(2, &[(0, 1, i64::MIN)])).is_err());
    assert!(check(&graph(3, &[(0, 1, i64::MAX), (1, 2, 1)])).is_err());
    let cycle = graph(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]);
    assert!(classified_exact(&cycle).unwrap() == false);
    for a in -4..=4 {
        for b in -4..=4 {
            for c in -4..=4 {
                let (a, b, c) = (a as i128, b as i128, c as i128);
                let repairs = b - a == 1 && c - b == 1 && a - c == 1;
                assert!(!repairs, "a potential repaired circulation 3");
            }
        }
    }
}
