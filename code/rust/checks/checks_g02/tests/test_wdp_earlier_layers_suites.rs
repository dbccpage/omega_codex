//! Finite model checks for the earlier-layer WDP nodes (layers 0, 1, 3, 4, 5).
//!
//! Rust port of `tests/test_wdp_earlier_layers_suites.py`. Section 1 holds small exact
//! domain models (integers, booleans, finite sets; no floats), section 2 holds one
//! `#[test]` per Python test method, with the same name.
//!
//! What these tests are: each one evaluates a small finite model that mirrors the shape
//! of statements in one Lean module (OWE-01, DER-31, 32, 34 to 46, 52, 56) and asserts
//! the outcome on the listed instances. They do not check the Lean theorems themselves;
//! the only contact with Lean is the reading of the JSON receipts in the OWE-01 test and
//! in the DER-56 receipt check.
//!
//! Differences from the Python file (each one deliberate):
//! - Python `Any`-typed models are given concrete or generic Rust types. Tagged strings
//!   and tagged tuples (separation responses, Source25 changes, statuses) are enums, so
//!   the Python "unknown tag" error branches cannot be reached and are not ported.
//! - `GeneratedPath.is_well_typed` is not ported: no Python test calls it.
//! - The Python file imports `random` but never uses it, so there is no PRNG here.
//! - Assertions that compare literals with literals, or an expression with itself, are
//!   dropped; where the surrounding comment named a property, an executed version is
//!   ported in its place. Each such place carries a "Python:" note below.
//! - The hygiene test scans this Rust file (all lines) in place of the Python file.

use codex_check_common::{read_json, repo_path};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// SECTION 0: enumeration helpers (stand-ins for itertools)
// ============================================================================

/// All length-`repeat` sequences over `items`, in the order of `itertools.product`.
fn product<T: Clone>(items: &[T], repeat: usize) -> Vec<Vec<T>> {
    let mut out: Vec<Vec<T>> = vec![Vec::new()];
    for _ in 0..repeat {
        let mut next = Vec::with_capacity(out.len() * items.len());
        for prefix in &out {
            for item in items {
                let mut seq = prefix.clone();
                seq.push(item.clone());
                next.push(seq);
            }
        }
        out = next;
    }
    out
}

/// All `r`-element subsequences of `items`, in the order of `itertools.combinations`.
fn combinations<T: Clone>(items: &[T], r: usize) -> Vec<Vec<T>> {
    if r == 0 {
        return vec![Vec::new()];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        for mut tail in combinations(&items[i + 1..], r - 1) {
            let mut combo = vec![items[i].clone()];
            combo.append(&mut tail);
            out.push(combo);
        }
    }
    out
}

const BOOLS: [bool; 2] = [false, true];

// ============================================================================
// SECTION 1: domain models
// ============================================================================

// --- OWE-01: S0 host substrate ---
const ALLOWED_S0_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];
const FORBIDDEN_S0_AXIOMS: [&str; 4] =
    ["Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"];
const DEFAULT_RECURSION_LIMIT: i64 = 1000;
const DEFAULT_MEMORY_BUDGET_MB: i64 = 256;

/// Checks a declared axiom list and two host limits against fixed thresholds.
fn validate_s0_host_environment(
    allowed_axioms: &[String],
    recursion_limit: i64,
    memory_budget_mb: i64,
) -> (bool, String) {
    if recursion_limit < 200 {
        return (false, format!("Host recursion limit {recursion_limit} below safe floor 200"));
    }
    if memory_budget_mb <= 0 {
        return (false, format!("Host memory budget {memory_budget_mb} must be positive"));
    }
    let ax_set: BTreeSet<&str> = allowed_axioms.iter().map(String::as_str).collect();
    let forbidden_hit: Vec<&str> =
        ax_set.iter().copied().filter(|a| FORBIDDEN_S0_AXIOMS.contains(a)).collect();
    if !forbidden_hit.is_empty() {
        return (false, format!("Forbidden host axiom(s) present: {forbidden_hit:?}"));
    }
    let unknown_hit: Vec<&str> =
        ax_set.iter().copied().filter(|a| !ALLOWED_S0_AXIOMS.contains(a)).collect();
    if !unknown_hit.is_empty() {
        return (false, format!("Unregistered host axiom(s) present: {unknown_hit:?}"));
    }
    (true, "OK".to_string())
}

fn strings(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

// --- DER-45: PrimitiveAdmissionFloor ---
struct ExhibitedCut<T> {
    carrier: Vec<T>,
    relation: Box<dyn Fn(&T, &T) -> bool>,
    first: T,
    second: T,
}

impl<T: PartialEq> ExhibitedCut<T> {
    /// Endpoints lie in the carrier, are related, and the relation is irreflexive on it.
    fn is_valid(&self) -> bool {
        if !self.carrier.contains(&self.first) || !self.carrier.contains(&self.second) {
            return false;
        }
        if !(self.relation)(&self.first, &self.second) {
            return false;
        }
        if self.carrier.iter().any(|x| (self.relation)(x, x)) {
            return false;
        }
        true
    }
}

fn forward_cut_bool() -> ExhibitedCut<bool> {
    ExhibitedCut {
        carrier: vec![false, true],
        relation: Box::new(|x, y| !*x && *y),
        first: false,
        second: true,
    }
}

fn reverse_cut_bool() -> ExhibitedCut<bool> {
    ExhibitedCut {
        carrier: vec![false, true],
        relation: Box::new(|x, y| *x && !*y),
        first: true,
        second: false,
    }
}

#[derive(Clone, Copy)]
enum SeparationResponse {
    UnaryMark,
    BinaryLink,
}

fn separation_item_cost(_response: SeparationResponse) -> i64 {
    2
}

fn separation_arity_cost(response: SeparationResponse) -> i64 {
    match response {
        SeparationResponse::UnaryMark => 1,
        SeparationResponse::BinaryLink => 2,
    }
}

// --- DER-31: GenerativeHistoryCompression ---
#[derive(Clone, Debug, PartialEq, Eq)]
struct TypedEdge<L> {
    src: i64,
    dst: i64,
    label: L,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct GeneratedPath<L> {
    src: i64,
    dst: i64,
    edges: Vec<TypedEdge<L>>,
}

fn edge<L>(src: i64, dst: i64, label: L) -> TypedEdge<L> {
    TypedEdge { src, dst, label }
}

fn path_nil<L>(x: i64) -> GeneratedPath<L> {
    GeneratedPath { src: x, dst: x, edges: Vec::new() }
}

fn path_cons<L: Clone>(head: &TypedEdge<L>, tail: &GeneratedPath<L>) -> Result<GeneratedPath<L>, String> {
    if head.dst != tail.src {
        return Err(format!("Incompatible edge end {} and tail start {}", head.dst, tail.src));
    }
    let mut edges = vec![head.clone()];
    edges.extend(tail.edges.iter().cloned());
    Ok(GeneratedPath { src: head.src, dst: tail.dst, edges })
}

fn path_comp<L: Clone>(p: &GeneratedPath<L>, q: &GeneratedPath<L>) -> Result<GeneratedPath<L>, String> {
    if p.dst != q.src {
        return Err(format!("Incompatible path endpoints: {} != {}", p.dst, q.src));
    }
    let mut edges = p.edges.clone();
    edges.extend(q.edges.iter().cloned());
    Ok(GeneratedPath { src: p.src, dst: q.dst, edges })
}

fn partial_replay<S, E>(step: &dyn Fn(&S, &E) -> Option<S>, events: &[E], state: S) -> Option<S> {
    let mut curr = state;
    for ev in events {
        curr = step(&curr, ev)?;
    }
    Some(curr)
}

fn transition_events<L: Clone>(path: &GeneratedPath<L>) -> Vec<L> {
    path.edges.iter().map(|e| e.label.clone()).collect()
}

/// Right fold of a path: `compose(generator(e1), compose(generator(e2), ... ident(end)))`.
fn path_fold<L, A>(
    ident: &dyn Fn(i64) -> A,
    compose: &dyn Fn(A, A) -> A,
    generator: &dyn Fn(&TypedEdge<L>) -> A,
    path: &GeneratedPath<L>,
) -> A {
    fn go<L, A>(
        ident: &dyn Fn(i64) -> A,
        compose: &dyn Fn(A, A) -> A,
        generator: &dyn Fn(&TypedEdge<L>) -> A,
        src: i64,
        edges: &[TypedEdge<L>],
    ) -> A {
        match edges.split_first() {
            None => ident(src),
            Some((head, tail)) => {
                compose(generator(head), go(ident, compose, generator, head.dst, tail))
            }
        }
    }
    go(ident, compose, generator, path.src, &path.edges)
}

/// `p` and `p_prime` are parallel and every listed question gives equal answers on
/// `u ; p ; v` and `u ; p_prime ; v`, for all composable `u`, `v` among `candidate_paths`.
fn context_eq<L: Clone, Q, A: PartialEq>(
    ask: &dyn Fn(&Q, &GeneratedPath<L>) -> A,
    questions_by_endpoints: &dyn Fn(i64, i64) -> Vec<Q>,
    candidate_paths: &[GeneratedPath<L>],
    p: &GeneratedPath<L>,
    p_prime: &GeneratedPath<L>,
) -> bool {
    if p.src != p_prime.src || p.dst != p_prime.dst {
        return false;
    }
    let (x, y) = (p.src, p.dst);
    for u in candidate_paths.iter().filter(|u| u.dst == x) {
        for v in candidate_paths.iter().filter(|v| v.src == y) {
            let lhs = path_comp(&path_comp(u, p).expect("u;p"), v).expect("u;p;v");
            let rhs = path_comp(&path_comp(u, p_prime).expect("u;p'"), v).expect("u;p';v");
            for q in questions_by_endpoints(u.src, v.dst) {
                if ask(&q, &lhs) != ask(&q, &rhs) {
                    return false;
                }
            }
        }
    }
    true
}

fn vertex_boundary<L>(path: &GeneratedPath<L>, vertex: i64) -> i64 {
    path.edges
        .iter()
        .map(|e| i64::from(vertex == e.dst) - i64::from(vertex == e.src))
        .sum()
}

// --- DER-32: GenesisConstruction ---
const LITERAL_ROOT: &str = "<>";

fn construct_typed_history_from_replay<E: Clone>(
    step: &dyn Fn(&i64, &E) -> Option<i64>,
    events: &[E],
    initial: i64,
) -> Option<GeneratedPath<E>> {
    let mut curr = initial;
    let mut typed_edges = Vec::new();
    for ev in events {
        let nxt = step(&curr, ev)?;
        typed_edges.push(edge(curr, nxt, ev.clone()));
        curr = nxt;
    }
    Some(GeneratedPath { src: initial, dst: curr, edges: typed_edges })
}

/// Prepends the supplied root event as a loop at the path start; refuses when that
/// event does not leave the start state fixed.
fn rooted_history<E: Clone>(
    step: &dyn Fn(&i64, &E) -> Option<i64>,
    supply: &dyn Fn(&str) -> E,
    path: &GeneratedPath<E>,
) -> Result<GeneratedPath<E>, String> {
    let root_ev = supply(LITERAL_ROOT);
    if step(&path.src, &root_ev) != Some(path.src) {
        return Err("Root supply event is not state-inert at initial state".to_string());
    }
    path_cons(&edge(path.src, path.src, root_ev), path)
}

// --- DER-34: FiniteDistinction (Wd2) ---
fn wd2_related<O: PartialEq>(
    observe: &dyn Fn(i64) -> O,
    update: &dyn Fn(i64, i64) -> i64,
    alphabet: &[i64],
    n: usize,
    s: i64,
    t: i64,
) -> bool {
    if n == 0 {
        return observe(s) == observe(t);
    }
    observe(s) == observe(t)
        && alphabet
            .iter()
            .all(|&sigma| wd2_related(observe, update, alphabet, n - 1, update(s, sigma), update(t, sigma)))
}

fn sharp_update(size: i64, state: i64, symbol: i64) -> i64 {
    if symbol == 0 {
        (state + 1).min(size - 1)
    } else {
        state
    }
}

fn sharp_observe(size: i64, state: i64) -> i64 {
    if size == 0 {
        return 0;
    }
    i64::from(state + 1 == size)
}

fn run_word(update: &dyn Fn(i64, i64) -> i64, s: i64, word: &[i64]) -> i64 {
    word.iter().fold(s, |curr, &sigma| update(curr, sigma))
}

/// A word of length `n + 1` separating `s` and `t`, given that they are related at
/// horizon `n` and not at horizon `n + 1`. Errors when that precondition fails.
fn find_shortest_separating_word<O: PartialEq>(
    observe: &dyn Fn(i64) -> O,
    update: &dyn Fn(i64, i64) -> i64,
    alphabet: &[i64],
    n: usize,
    s: i64,
    t: i64,
) -> Result<Vec<i64>, String> {
    if !wd2_related(observe, update, alphabet, n, s, t) {
        return Err("States s and t are already separated at horizon n".to_string());
    }
    if wd2_related(observe, update, alphabet, n + 1, s, t) {
        return Err("States s and t are still related at horizon n + 1".to_string());
    }
    if n == 0 {
        for &sigma in alphabet {
            if observe(update(s, sigma)) != observe(update(t, sigma)) {
                return Ok(vec![sigma]);
            }
        }
        panic!("R_1 false but no 1-step separating symbol found");
    }
    for &sigma in alphabet {
        let (s_next, t_next) = (update(s, sigma), update(t, sigma));
        if !wd2_related(observe, update, alphabet, n, s_next, t_next) {
            let mut word = vec![sigma];
            word.extend(find_shortest_separating_word(observe, update, alphabet, n - 1, s_next, t_next)?);
            return Ok(word);
        }
    }
    panic!("R_(n+1) false but no witness branch found");
}

fn report_trace<R>(
    update: &dyn Fn(i64, i64) -> i64,
    report: &dyn Fn(i64, i64) -> R,
    s: i64,
    word: &[i64],
) -> Vec<R> {
    let mut out = Vec::new();
    let mut curr = s;
    for &sigma in word {
        out.push(report(curr, sigma));
        curr = update(curr, sigma);
    }
    out
}

/// Greedy classes: each state joins the first class whose representative it relates to.
fn compute_partition_classes(states: &[i64], rel: &dyn Fn(i64, i64) -> bool) -> Vec<Vec<i64>> {
    let mut classes: Vec<Vec<i64>> = Vec::new();
    for &s in states {
        match classes.iter_mut().find(|c| rel(s, c[0])) {
            Some(class) => class.push(s),
            None => classes.push(vec![s]),
        }
    }
    classes
}

// --- DER-35: RelationalRetention ---
type PairSet = BTreeSet<(i64, i64)>;
type StepRel<'a> = &'a dyn Fn(&str, i64, i64) -> bool;

fn is_bisimulation(
    states: &[i64],
    labels: &[&str],
    step_rel: StepRel,
    report: &dyn Fn(i64) -> i64,
    rel_pairs: &PairSet,
) -> bool {
    for &(x, y) in rel_pairs {
        if report(x) != report(y) {
            return false;
        }
        for &lbl in labels {
            for &x_next in states {
                if step_rel(lbl, x, x_next)
                    && !states
                        .iter()
                        .any(|&y_next| step_rel(lbl, y, y_next) && rel_pairs.contains(&(x_next, y_next)))
                {
                    return false;
                }
            }
            for &y_next in states {
                if step_rel(lbl, y, y_next)
                    && !states
                        .iter()
                        .any(|&x_next| step_rel(lbl, x, x_next) && rel_pairs.contains(&(x_next, y_next)))
                {
                    return false;
                }
            }
        }
    }
    true
}

fn refinement_step_rel(
    states: &[i64],
    labels: &[&str],
    step_rel: StepRel,
    report: &dyn Fn(i64) -> i64,
    rel_pairs: &PairSet,
) -> PairSet {
    let mut refined = PairSet::new();
    for &(x, y) in rel_pairs {
        if report(x) != report(y) {
            continue;
        }
        let forth_ok = labels.iter().all(|&lbl| {
            states.iter().filter(|&&x_next| step_rel(lbl, x, x_next)).all(|&x_next| {
                states
                    .iter()
                    .any(|&y_next| step_rel(lbl, y, y_next) && rel_pairs.contains(&(x_next, y_next)))
            })
        });
        let back_ok = labels.iter().all(|&lbl| {
            states.iter().filter(|&&y_next| step_rel(lbl, y, y_next)).all(|&y_next| {
                states
                    .iter()
                    .any(|&x_next| step_rel(lbl, x, x_next) && rel_pairs.contains(&(x_next, y_next)))
            })
        });
        if forth_ok && back_ok {
            refined.insert((x, y));
        }
    }
    refined
}

fn approximation_rel(
    states: &[i64],
    labels: &[&str],
    step_rel: StepRel,
    report: &dyn Fn(i64) -> i64,
    depth: usize,
) -> PairSet {
    let mut curr = PairSet::new();
    for &x in states {
        for &y in states {
            if report(x) == report(y) {
                curr.insert((x, y));
            }
        }
    }
    for _ in 0..depth {
        curr = refinement_step_rel(states, labels, step_rel, report, &curr);
    }
    curr
}

/// Transitive closure of `edge` on `states` (not reflexive).
fn reach_closure(states: &[i64], edge_rel: &dyn Fn(i64, i64) -> bool) -> PairSet {
    let mut reach = PairSet::new();
    for &x in states {
        for &y in states {
            if edge_rel(x, y) {
                reach.insert((x, y));
            }
        }
    }
    loop {
        let mut changed = false;
        let mut new_pairs = reach.clone();
        for &(x, y) in &reach {
            for &z in states {
                if reach.contains(&(y, z)) && !new_pairs.contains(&(x, z)) {
                    new_pairs.insert((x, z));
                    changed = true;
                }
            }
        }
        reach = new_pairs;
        if !changed {
            return reach;
        }
    }
}

// --- DER-36: RetentionChoices ---
struct RetentionPacket<I, X, O> {
    update: Box<dyn Fn(&I, &X) -> X>,
    readout: Box<dyn Fn(&X) -> O>,
    comparison: Box<dyn Fn(&O, &O) -> bool>,
}

fn assemble_packet<I, X, O>(
    update: impl Fn(&I, &X) -> X + 'static,
    readout: impl Fn(&X) -> O + 'static,
    comparison: impl Fn(&O, &O) -> bool + 'static,
) -> RetentionPacket<I, X, O> {
    RetentionPacket {
        update: Box::new(update),
        readout: Box::new(readout),
        comparison: Box::new(comparison),
    }
}

fn run_packet<I, X>(update: &dyn Fn(&I, &X) -> X, word: &[I], x: X) -> X {
    word.iter().fold(x, |curr, i| update(i, &curr))
}

fn forward_approximation_packet<I, X, O>(
    packet: &RetentionPacket<I, X, O>,
    inputs: &[I],
    depth: usize,
    x: &X,
    y: &X,
) -> bool {
    if depth == 0 {
        return (packet.comparison)(&(packet.readout)(x), &(packet.readout)(y));
    }
    forward_approximation_packet(packet, inputs, depth - 1, x, y)
        && inputs.iter().all(|i| {
            forward_approximation_packet(
                packet,
                inputs,
                depth - 1,
                &(packet.update)(i, x),
                &(packet.update)(i, y),
            )
        })
}

fn nontransitive_tolerance_three(x: &str, y: &str) -> bool {
    !((x == "a" && y == "c") || (x == "c" && y == "a"))
}

// --- DER-37: Source25PairTransport ---
type VertexMap<'a> = &'a dyn Fn(i64) -> i64;
type Table<'a> = &'a dyn Fn(i64, i64) -> i64;
type PushFn = fn(&[i64], VertexMap, Table, i64, i64) -> i64;
type Triple = (i64, i64, i64);

fn sum_on(xs: &[i64], f: &dyn Fn(i64) -> i64) -> i64 {
    xs.iter().map(|&x| f(x)).sum()
}

fn incidence_entry_fn(q: VertexMap, target: i64, source: i64) -> i64 {
    i64::from(q(source) == target)
}

/// Sum of `table` over the fibre of `(i, j)` under `q x q`.
fn fiber_push(vertices: &[i64], q: VertexMap, table: Table, i: i64, j: i64) -> i64 {
    sum_on(vertices, &|x| {
        sum_on(vertices, &|y| if q(x) == i && q(y) == j { table(x, y) } else { 0 })
    })
}

/// The `(i, j)` entry of `B * table * B^T` for the 0/1 incidence matrix `B` of `q`.
fn matrix_push(vertices: &[i64], q: VertexMap, table: Table, i: i64, j: i64) -> i64 {
    sum_on(vertices, &|y| {
        sum_on(vertices, &|x| incidence_entry_fn(q, i, x) * table(x, y)) * incidence_entry_fn(q, j, y)
    })
}

fn way_round(x: i64, y: i64, z: i64) -> Triple {
    if x < y && x < z {
        (x, y, z)
    } else if y < z {
        (y, z, x)
    } else {
        (z, x, y)
    }
}

fn normalize_triples(triples: &[Triple]) -> Vec<Triple> {
    let mut dedup: Vec<Triple> = Vec::new();
    for t in triples {
        if !dedup.contains(t) {
            dedup.push(*t);
        }
    }
    dedup.sort();
    dedup
}

fn identification_map(x: i64, y: i64, vertex: i64) -> i64 {
    if vertex == y {
        x
    } else {
        vertex - i64::from(y < vertex)
    }
}

fn carry_triples(q: VertexMap, filled: &[Triple]) -> Vec<Triple> {
    let mut mapped = Vec::new();
    for &(t0, t1, t2) in filled {
        let (a, b, c) = (q(t0), q(t1), q(t2));
        if a != b && b != c && c != a {
            mapped.push(way_round(a, b, c));
        }
    }
    normalize_triples(&mapped)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Source25State {
    n: i64,
    r_mat: Vec<Vec<i64>>,
    s_mat: Vec<Vec<i64>>,
    filled: Vec<Triple>,
}

fn mat_entry(mat: &[Vec<i64>], a: i64, b: i64) -> i64 {
    if a >= 0 && b >= 0 {
        if let Some(row) = mat.get(a as usize) {
            if let Some(v) = row.get(b as usize) {
                return *v;
            }
        }
    }
    0
}

impl Source25State {
    fn r(&self, a: i64, b: i64) -> i64 {
        mat_entry(&self.r_mat, a, b)
    }
    fn s(&self, a: i64, b: i64) -> i64 {
        mat_entry(&self.s_mat, a, b)
    }
}

fn table_to_mat(n: i64, f: &dyn Fn(i64, i64) -> i64) -> Vec<Vec<i64>> {
    (0..n).map(|i| (0..n).map(|j| f(i, j)).collect()).collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel25 {
    R,
    S,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
    Identify(i64, i64),
    Remove(Rel25, i64, i64),
    Fill(i64, i64, i64),
    AddTerm,
    AddAssertion(Rel25, i64, i64),
}

fn source25_enabled(state: &Source25State, change: &Change) -> bool {
    let n = state.n;
    match *change {
        Change::Identify(x, y) => 0 <= x && x < y && y < n,
        Change::Remove(rel, x, y) => {
            let cnt = match rel {
                Rel25::R => state.r(x, y),
                Rel25::S => state.s(x, y),
            };
            0 <= x && x < n && 0 <= y && y < n && cnt > 0
        }
        Change::Fill(x, y, z) => {
            0 <= x && x < y && y < n && x < z && z < n && y != z && !state.filled.contains(&(x, y, z))
        }
        Change::AddTerm => true,
        Change::AddAssertion(_, x, y) => 0 <= x && x < n && 0 <= y && y < n,
    }
}

/// One Source25 step, with the pair tables carried by `push_fn`; `None` when refused.
fn source25_step_with(push_fn: PushFn, state: &Source25State, change: &Change) -> Option<Source25State> {
    if !source25_enabled(state, change) {
        return None;
    }
    let verts: Vec<i64> = (0..state.n).collect();
    let r_tab = |a: i64, b: i64| state.r(a, b);
    let s_tab = |a: i64, b: i64| state.s(a, b);
    let bump = |tab: &dyn Fn(i64, i64) -> i64, x: i64, y: i64, delta: i64| {
        table_to_mat(state.n, &|a, b| if a == x && b == y { tab(a, b) + delta } else { tab(a, b) })
    };
    Some(match *change {
        Change::Identify(x, y) => {
            let q = |v: i64| identification_map(x, y, v);
            let new_n = state.n - 1;
            Source25State {
                n: new_n,
                r_mat: table_to_mat(new_n, &|i, j| push_fn(&verts, &q, &r_tab, i, j)),
                s_mat: table_to_mat(new_n, &|i, j| push_fn(&verts, &q, &s_tab, i, j)),
                filled: carry_triples(&q, &state.filled),
            }
        }
        Change::AddTerm => {
            let q_id = |v: i64| v;
            let new_n = state.n + 1;
            Source25State {
                n: new_n,
                r_mat: table_to_mat(new_n, &|i, j| push_fn(&verts, &q_id, &r_tab, i, j)),
                s_mat: table_to_mat(new_n, &|i, j| push_fn(&verts, &q_id, &s_tab, i, j)),
                filled: state.filled.clone(),
            }
        }
        Change::Fill(x, y, z) => {
            let mut triples = vec![(x, y, z)];
            triples.extend(state.filled.iter().copied());
            Source25State {
                n: state.n,
                r_mat: state.r_mat.clone(),
                s_mat: state.s_mat.clone(),
                filled: normalize_triples(&triples),
            }
        }
        Change::Remove(rel, x, y) | Change::AddAssertion(rel, x, y) => {
            let delta = if matches!(change, Change::Remove(..)) { -1 } else { 1 };
            match rel {
                Rel25::R => Source25State {
                    n: state.n,
                    r_mat: bump(&r_tab, x, y, delta),
                    s_mat: state.s_mat.clone(),
                    filled: state.filled.clone(),
                },
                Rel25::S => Source25State {
                    n: state.n,
                    r_mat: state.r_mat.clone(),
                    s_mat: bump(&s_tab, x, y, delta),
                    filled: state.filled.clone(),
                },
            }
        }
    })
}

fn source25_addition_price(change: &Change) -> (i64, i64) {
    match change {
        Change::AddTerm => (1, 0),
        Change::AddAssertion(..) => (0, 1),
        _ => (0, 0),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Source25Execution {
    final_state: Source25State,
    states: Vec<Source25State>,
    occurrences: Vec<Change>,
    term_additions: i64,
    assertion_additions: i64,
}

type StepFn<'a> = &'a dyn Fn(&Source25State, &Change) -> Option<Source25State>;

/// Runs all changes in order; `None` as soon as one is refused.
fn source25_execute(step_fn: StepFn, initial: &Source25State, changes: &[Change]) -> Option<Source25Execution> {
    let Some((head, rest)) = changes.split_first() else {
        return Some(Source25Execution {
            final_state: initial.clone(),
            states: vec![initial.clone()],
            occurrences: Vec::new(),
            term_additions: 0,
            assertion_additions: 0,
        });
    };
    let after = step_fn(initial, head)?;
    let tail = source25_execute(step_fn, &after, rest)?;
    let (p_term, p_ass) = source25_addition_price(head);
    let mut states = vec![initial.clone()];
    states.extend(tail.states);
    let mut occurrences = vec![*head];
    occurrences.extend(tail.occurrences);
    Some(Source25Execution {
        final_state: tail.final_state,
        states,
        occurrences,
        term_additions: p_term + tail.term_additions,
        assertion_additions: p_ass + tail.assertion_additions,
    })
}

// --- DER-38: CochainTransport ---
/// First candidate `r` with `y == x + d(r)`, if any.
fn cochain_repairs<X: PartialEq + Copy>(
    add: &dyn Fn(X, X) -> X,
    d: &dyn Fn(i64) -> X,
    r_candidates: &[i64],
    x: X,
    y: X,
) -> Option<i64> {
    r_candidates.iter().copied().find(|&r| y == add(x, d(r)))
}

// --- DER-39: BehavioralQuotient ---
fn bq_run<C>(action: &dyn Fn(&C, i64) -> i64, word: &[C], x: i64) -> i64 {
    word.iter().fold(x, |curr, c| action(c, curr))
}

/// Equal observations after every context word of length at most `depth`.
fn bq_bounded_eq<C: Clone, O: PartialEq>(
    action: &dyn Fn(&C, i64) -> i64,
    observe: &dyn Fn(i64) -> O,
    contexts: &[C],
    depth: usize,
    x: i64,
    y: i64,
) -> bool {
    for length in 0..=depth {
        for word in product(contexts, length) {
            if observe(bq_run(action, &word, x)) != observe(bq_run(action, &word, y)) {
                return false;
            }
        }
    }
    true
}

// --- DER-40: ContextReflection ---
type Name = &'static str;
type NamePairs = BTreeSet<(Name, Name)>;

#[derive(Clone)]
struct ContextSystem {
    carrier: Vec<Name>,
    contexts: Vec<()>,
    rel_pairs: NamePairs,
    act: fn(&(), Name) -> Name,
}

impl ContextSystem {
    fn rel(&self, x: Name, y: Name) -> bool {
        self.rel_pairs.contains(&(x, y))
    }

    /// Every context action maps related pairs to related pairs.
    fn is_congruent(&self) -> bool {
        self.contexts.iter().all(|c| {
            self.rel_pairs
                .iter()
                .all(|&(x, y)| self.rel_pairs.contains(&((self.act)(c, x), (self.act)(c, y))))
        })
    }
}

/// Least relation containing `rel_pairs` that is reflexive, symmetric, transitive and
/// closed under the context action.
fn context_reflection_closure(sys: &ContextSystem) -> ContextSystem {
    let mut pairs = sys.rel_pairs.clone();
    for &x in &sys.carrier {
        pairs.insert((x, x));
    }
    loop {
        let mut changed = false;
        let mut next_pairs = pairs.clone();
        for &(x, y) in &pairs {
            if next_pairs.insert((y, x)) {
                changed = true;
            }
            for c in &sys.contexts {
                if next_pairs.insert(((sys.act)(c, x), (sys.act)(c, y))) {
                    changed = true;
                }
            }
        }
        for (x, y) in next_pairs.clone() {
            for &z in &sys.carrier {
                if next_pairs.contains(&(y, z)) && next_pairs.insert((x, z)) {
                    changed = true;
                }
            }
        }
        pairs = next_pairs;
        if !changed {
            break;
        }
    }
    ContextSystem { rel_pairs: pairs, ..sys.clone() }
}

fn three_report(x: Name) -> bool {
    match x {
        "left" | "middle" => false,
        "right" => true,
        other => panic!("unknown state {other}"),
    }
}

fn three_act(_c: &(), x: Name) -> Name {
    match x {
        "left" => "left",
        "middle" | "right" => "right",
        other => panic!("unknown state {other}"),
    }
}

fn build_three_countermodel() -> ContextSystem {
    let carrier: Vec<Name> = vec!["left", "middle", "right"];
    let mut rel_pairs = NamePairs::new();
    for &x in &carrier {
        for &y in &carrier {
            if three_report(x) == three_report(y) {
                rel_pairs.insert((x, y));
            }
        }
    }
    ContextSystem { carrier, contexts: vec![()], rel_pairs, act: three_act }
}

// --- DER-41: FaithfulRepresentation ---
fn scan_list(accept: &dyn Fn(i64) -> bool, xs: &[i64]) -> Option<i64> {
    xs.iter().copied().find(|&x| accept(x))
}

fn enumeration_prefix(enumerate_fn: &dyn Fn(i64) -> i64, n: i64) -> Vec<i64> {
    (0..n).map(enumerate_fn).collect()
}

/// Alternates proposals with canonical items; stops when the canonical list runs out.
fn interleave_lists(proposals: &[i64], canonical: &[i64]) -> Vec<i64> {
    if canonical.is_empty() {
        return Vec::new();
    }
    if proposals.is_empty() {
        return canonical.to_vec();
    }
    let mut out = vec![proposals[0], canonical[0]];
    out.extend(interleave_lists(&proposals[1..], &canonical[1..]));
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AnchorRecord {
    problem: String,
    assumptions: Vec<String>,
    authorization: Vec<String>,
    witness_root: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct GuardedFrame {
    anchor: AnchorRecord,
    spent: i64,
    ceiling: i64,
}

fn is_guarded_step(a: &GuardedFrame, b: &GuardedFrame) -> bool {
    b.anchor == a.anchor && b.ceiling == a.ceiling && b.spent == a.spent + 1 && b.spent <= b.ceiling
}

// --- DER-42: GuardedHistoryCoherence ---
fn ghc_run<S, E>(step: &dyn Fn(&S, &E) -> Option<S>, s: S, events: &[E]) -> Option<S> {
    let mut curr = s;
    for e in events {
        curr = step(&curr, e)?;
    }
    Some(curr)
}

fn count_step(c: &i64, b: &bool) -> Option<i64> {
    if *b {
        Some(c + 1)
    } else if *c > 0 {
        Some(c - 1)
    } else {
        None
    }
}

fn cochain_total<E>(phi: &dyn Fn(&E) -> i64, word: &[E]) -> i64 {
    word.iter().map(phi).sum()
}

// --- DER-43: ObserverDescent (points and contexts are booleans) ---
fn union_report(owner: fn(bool) -> bool, sections: fn(bool, bool) -> bool) -> impl Fn(bool) -> bool {
    move |x| sections(owner(x), x)
}

fn sections_compatible(
    points: &[bool],
    contexts: &[bool],
    member: &dyn Fn(bool, bool) -> bool,
    sections: &dyn Fn(bool, bool) -> bool,
) -> bool {
    for &i in contexts {
        for &j in contexts {
            for &x in points {
                if member(i, x) && member(j, x) && sections(i, x) != sections(j, x) {
                    return false;
                }
            }
        }
    }
    true
}

fn global_restricts(
    points: &[bool],
    contexts: &[bool],
    member: &dyn Fn(bool, bool) -> bool,
    sections: &dyn Fn(bool, bool) -> bool,
    global_fn: &dyn Fn(bool) -> bool,
) -> bool {
    for &i in contexts {
        for &x in points {
            if member(i, x) && global_fn(x) != sections(i, x) {
                return false;
            }
        }
    }
    true
}

// --- DER-44: OriginalGenesisObserver (data and contexts are unit, states are booleans) ---
type Word = Vec<()>;

#[derive(Clone, Copy)]
struct GenesisObserver {
    initial: bool,
    update: fn(&(), bool) -> bool,
    profile: fn(bool) -> bool,
    context: fn(&(), &[()]) -> Word,
    terminal: fn(&()) -> &'static str,
}

fn history_update(update: fn(&(), bool) -> bool, word: &[()], state: bool) -> bool {
    word.iter().fold(state, |curr, d| update(d, curr))
}

fn observer_reached(obs: &GenesisObserver, word: &[()]) -> bool {
    history_update(obs.update, word, obs.initial)
}

fn observer_history_profile(obs: &GenesisObserver, word: &[()]) -> bool {
    (obs.profile)(observer_reached(obs, word))
}

struct AdaptedTypedLayers {
    memory_initial: bool,
    memory_update: fn(&(), bool) -> bool,
    memory_readout: fn(bool) -> bool,
    history_reaccess: Box<dyn Fn(&[()]) -> bool>,
    presentation_report: Box<dyn Fn(&[()]) -> bool>,
    input_contexts: fn(&(), &[()]) -> Word,
    grammar_terminal: fn(&()) -> &'static str,
    evaluator: Option<()>,
    policy: Option<()>,
}

fn adapt_original_observer(obs: &GenesisObserver) -> AdaptedTypedLayers {
    let (o1, o2) = (*obs, *obs);
    AdaptedTypedLayers {
        memory_initial: obs.initial,
        memory_update: obs.update,
        memory_readout: obs.profile,
        history_reaccess: Box::new(move |w| observer_reached(&o1, w)),
        presentation_report: Box::new(move |w| observer_history_profile(&o2, w)),
        input_contexts: obs.context,
        grammar_terminal: obs.terminal,
        evaluator: None,
        policy: None,
    }
}

fn recover_original_fields(layers: &AdaptedTypedLayers) -> GenesisObserver {
    GenesisObserver {
        initial: layers.memory_initial,
        update: layers.memory_update,
        profile: layers.memory_readout,
        context: layers.input_contexts,
        terminal: layers.grammar_terminal,
    }
}

fn forgotten_history_context(_c: &(), word: &[()]) -> Word {
    if word.is_empty() {
        vec![()]
    } else {
        Vec::new()
    }
}

// --- DER-46: PrimitiveContextFloor ---
fn plug_context(d: i64, context: &[Option<i64>]) -> Vec<i64> {
    context.iter().map(|slot| slot.unwrap_or(d)).collect()
}

fn mask_datum(d: i64, tuple_v: &[i64]) -> Vec<Option<i64>> {
    tuple_v.iter().map(|&x| if x == d { None } else { Some(x) }).collect()
}

fn recognizes_datum(tuple_v: &[i64], d: i64, context: &[Option<i64>]) -> bool {
    context.contains(&None) && plug_context(d, context) == tuple_v
}

fn apart_by_tuple(tuple_v: &[i64], a: i64, b: i64) -> bool {
    [mask_datum(a, tuple_v), mask_datum(b, tuple_v)].iter().any(|ctx| {
        recognizes_datum(tuple_v, a, ctx) != recognizes_datum(tuple_v, b, ctx)
    })
}

// --- DER-52: LocalCompatibility ---
type Bits3 = (bool, bool, bool);

fn repair_class_3bit(x: Bits3, y: Bits3) -> bool {
    x.2 == y.2 && (x.0 ^ x.1) == (y.0 ^ y.1)
}

fn complete_observer_3bit(x: Bits3) -> (bool, bool) {
    (x.0 ^ x.1, x.2)
}

fn binary_decoder_3bit(r: (bool, bool)) -> Bits3 {
    (false, r.0, r.1)
}

fn iabs(a: i64) -> i64 {
    if a < 0 {
        -a
    } else {
        a
    }
}

// --- DER-56: BridgeObligationReductions ---
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Open,
    ControlOnly,
    Discharged,
}

const STATUSES: [Status; 3] = [Status::Open, Status::ControlOnly, Status::Discharged];

fn status_rank(s: Status) -> i64 {
    match s {
        Status::Open => 0,
        Status::ControlOnly => 1,
        Status::Discharged => 2,
    }
}

fn end_to_end_5(v: &[Status]) -> bool {
    assert_eq!(v.len(), 5);
    v.iter().all(|&s| s == Status::Discharged)
}

fn controls_run_5(v: &[Status]) -> bool {
    assert_eq!(v.len(), 5);
    v.iter().all(|&s| s != Status::Open)
}

fn wdp_pair_defect(adj: &dyn Fn(bool, bool) -> bool, u: bool, v: bool) -> bool {
    adj(u, v) || adj(v, u)
}

fn iter_step<S>(step: &dyn Fn(S) -> S, n: usize, s: S) -> S {
    (0..n).fold(s, |curr, _| step(curr))
}

type P2 = (bool, bool);
const STATES_2X2: [P2; 4] = [(false, false), (false, true), (true, false), (true, true)];

fn step4_triv(p: P2) -> P2 {
    (!p.0, p.1)
}

fn step4_sheet(p: P2) -> P2 {
    (!p.0, if p.0 { !p.1 } else { p.1 })
}

fn step4_sheet_dual(p: P2) -> P2 {
    (!p.0, if p.0 { p.1 } else { !p.1 })
}

fn lift_from_bits(f_ff: bool, f_ft: bool, f_tf: bool, f_tt: bool, p: P2) -> P2 {
    match p {
        (false, false) => (true, f_ff),
        (false, true) => (true, f_ft),
        (true, false) => (false, f_tf),
        (true, true) => (false, f_tt),
    }
}

fn is_two_step_irrefl(step_fn: &dyn Fn(P2) -> P2) -> bool {
    STATES_2X2.iter().all(|&p| step_fn(step_fn(p)) != p)
}

fn two_orbit_triangle_cost(w1: i64, w2: i64, v1: i64, v2: i64, v3: i64) -> i64 {
    w1 * v1.abs() + w2 * (v2.abs() + v3.abs())
}

// The landmark functions are only called with s >= 1 and i >= 0, where Rust `/` and `%`
// agree with Python `//` and `%`.
fn landmark_index(s: i64, i: i64) -> i64 {
    i / s
}

fn landmark_offset(s: i64, i: i64) -> i64 {
    i % s
}

fn landmark_complement(s: i64, i: i64) -> i64 {
    s - (i % s)
}

fn uniform_interior_tag(_i: i64) -> bool {
    true
}

fn uniform_mutated_radius_d_profile(n: i64, d: i64, i: i64) -> (bool, bool, bool) {
    (i <= d, n <= i + d, uniform_interior_tag(i))
}

fn encode_quot(target_quot: &dyn Fn(i64) -> i64, h: i64) -> i64 {
    target_quot(h)
}

fn sliding_window_encode(w: u32, h: i64) -> i64 {
    h % (1i64 << w)
}

fn untagged_refl_step(data: &[i64]) -> (Vec<i64>, (i64, i64)) {
    let n = data.len() as i64;
    let mut out = data.to_vec();
    out.push(n);
    (out, (n - 1, n))
}

fn dedup_single_step(t: i64) -> (Vec<i64>, (i64, i64)) {
    (vec![t], (t, t))
}

/// The observation at step `n + 1` differs from the observations at steps `0..=n`.
fn acquires_fresh_at<S: Clone, O: PartialEq>(
    step_fn: &dyn Fn(S) -> S,
    obs_fn: &dyn Fn(&S) -> O,
    s0: S,
    n: usize,
) -> bool {
    let target = obs_fn(&iter_step(step_fn, n + 1, s0.clone()));
    (0..=n).all(|k| target != obs_fn(&iter_step(step_fn, k, s0.clone())))
}

fn step_fin3(x: i64) -> i64 {
    (x + 1) % 3
}

fn endogenous_run(guard_fn: &dyn Fn(i64) -> bool, step_fn: &dyn Fn(i64) -> i64, fuel: usize, s: i64) -> i64 {
    let mut curr = s;
    for _ in 0..fuel {
        if guard_fn(curr) {
            curr = step_fn(curr);
        } else {
            break;
        }
    }
    curr
}

fn external_sched_run(step_fn: &dyn Fn(i64) -> i64, schedule: &[bool], s: i64) -> i64 {
    schedule.iter().fold(s, |curr, &cmd| if cmd { step_fn(curr) } else { curr })
}

fn below_target_guard(target: i64, s: i64) -> bool {
    s < target
}

fn rel2_from_bits(r_ff: bool, r_ft: bool, r_tf: bool, r_tt: bool, x: bool, y: bool) -> bool {
    match (x, y) {
        (false, false) => r_ff,
        (false, true) => r_ft,
        (true, false) => r_tf,
        (true, true) => r_tt,
    }
}

fn is_irrefl2(rel_fn: &dyn Fn(bool, bool) -> bool) -> bool {
    !rel_fn(false, false) && !rel_fn(true, true)
}

fn is_inhabited2(rel_fn: &dyn Fn(bool, bool) -> bool) -> bool {
    rel_fn(false, true) || rel_fn(true, false)
}

fn tri_comp(s01: i64, s12: i64, s02: i64, v0: i64, v1: i64, v2: i64) -> i64 {
    s01 * (v1 - v0) + s12 * (v2 - v1) + s02 * (v2 - v0)
}

fn simplex_min_vertices(k: i64) -> i64 {
    k + 1
}

// ============================================================================
// SECTION 2: tests
// ============================================================================

// ---- OWE-01 (S0-HOST-SUBSTRATE) ----

/// Reads the DAG and every receipt named in its Lean inventory. Checks the OWE-01
/// admission wiring, that every DERIVED node has a `requires_admission` edge from
/// OWE-01, and that every theorem's recorded axiom list is a subset of
/// {propext, Quot.sound}. This reads recorded receipts; it does not run Lean.
#[test]
fn test_host_substrate_receipt_axioms_and_dag_wiring() {
    let dag = read_json("dag/derivation_dag.json").expect("derivation DAG");
    let nodes = dag["nodes"].as_array().expect("nodes array");
    let owe01 = nodes.iter().find(|n| n["id"] == "OWE-01").expect("OWE-01 node");
    assert_eq!(owe01["defines_admissions"], serde_json::json!(["S0_lean_core_host"]));
    assert_eq!(dag["admissions_catalog"]["S0_lean_core_host"], "OWE-01");

    let adm_edges_from_owe01: BTreeSet<&str> = dag["edges"]
        .as_array()
        .expect("edges array")
        .iter()
        .filter(|e| e["from"] == "OWE-01" && e["kind"] == "requires_admission")
        .map(|e| e["to"].as_str().expect("edge target"))
        .collect();
    let derived_ids: BTreeSet<&str> = nodes
        .iter()
        .filter(|n| n["bucket"] == "DERIVED")
        .map(|n| n["id"].as_str().expect("node id"))
        .collect();
    assert!(!derived_ids.is_empty());
    let missing: Vec<&&str> = derived_ids.difference(&adm_edges_from_owe01).collect();
    assert!(missing.is_empty(), "DERIVED nodes without an OWE-01 admission edge: {missing:?}");

    // Python named the third counter "both propext and Quot.sound"; what it counts is
    // "contains Quot.sound", so it is named that here.
    let mut pure_core: u64 = 0;
    let mut propext_only: u64 = 0;
    let mut with_quot_sound: u64 = 0;
    let mut expected_total: u64 = 0;
    let inventory = dag["lean_inventory"].as_array().expect("lean_inventory array");
    for inv in inventory {
        let receipt_rel = inv["receipt"].as_str().expect("receipt path");
        let rec = read_json(receipt_rel).expect("receipt");
        let allowed: Vec<String> = rec["allowed_axioms"]
            .as_array()
            .unwrap_or_else(|| panic!("{receipt_rel}: allowed_axioms"))
            .iter()
            .map(|a| a.as_str().expect("axiom name").to_string())
            .collect();
        let (ok, msg) =
            validate_s0_host_environment(&allowed, DEFAULT_RECURSION_LIMIT, DEFAULT_MEMORY_BUDGET_MB);
        assert!(ok, "{receipt_rel}: {msg}");
        let deps = rec["dependencies"]
            .as_object()
            .unwrap_or_else(|| panic!("{receipt_rel}: dependencies"));
        for (thm, ax_list) in deps {
            let ax_set: BTreeSet<&str> = ax_list
                .as_array()
                .unwrap_or_else(|| panic!("{receipt_rel}: {thm}"))
                .iter()
                .map(|a| a.as_str().expect("axiom name"))
                .collect();
            assert!(
                ax_set.iter().all(|a| ALLOWED_S0_AXIOMS.contains(a)),
                "{receipt_rel}: {thm} uses {ax_set:?}"
            );
            if ax_set.is_empty() {
                pure_core += 1;
            } else if ax_set.len() == 1 && ax_set.contains("propext") {
                propext_only += 1;
            } else if ax_set.contains("Quot.sound") {
                with_quot_sound += 1;
            }
        }
        expected_total += inv["theorems_checked"].as_u64().expect("theorems_checked");
    }
    assert!(expected_total >= 1256);
    assert_eq!(pure_core + propext_only + with_quot_sound, expected_total);
    assert!(with_quot_sound > 0);
}

#[test]
fn test_host_substrate_negative_controls_and_mutations() {
    // A listed forbidden axiom is refused with the "Forbidden" message.
    for bad_ax in ["Classical.choice", "sorryAx", "Lean.ofReduceBool"] {
        let (ok, msg) = validate_s0_host_environment(
            &strings(&["propext", bad_ax]),
            DEFAULT_RECURSION_LIMIT,
            DEFAULT_MEMORY_BUDGET_MB,
        );
        assert!(!ok);
        assert!(msg.contains("Forbidden host axiom"), "{msg}");
    }
    // A low recursion limit or a zero memory budget is refused.
    let (ok_rec, _) = validate_s0_host_environment(&strings(&["propext"]), 50, DEFAULT_MEMORY_BUDGET_MB);
    assert!(!ok_rec);
    let (ok_mem, _) = validate_s0_host_environment(&strings(&["propext"]), DEFAULT_RECURSION_LIMIT, 0);
    assert!(!ok_mem);
}

// ---- DER-45 (PrimitiveAdmissionFloor) ----

#[test]
fn test_endpoints_apart_and_subsingleton_refusal() {
    // No cut on an empty carrier (the endpoints cannot lie in it) or on a singleton.
    let empty: ExhibitedCut<i64> =
        ExhibitedCut { carrier: vec![], relation: Box::new(|_, _| true), first: 0, second: 0 };
    assert!(!empty.is_valid());
    for val_tt in BOOLS {
        let cut_unit =
            ExhibitedCut { carrier: vec![0i64], relation: Box::new(move |_, _| val_tt), first: 0, second: 0 };
        assert!(!cut_unit.is_valid());

        // Python: asserted `rel_true(0, 0)` and `not rel_false(0, 0)` on bare lambdas.
        // Executed version on the singleton cut: the always-true relation has a related
        // endpoint pair but is not irreflexive; the always-false relation is irreflexive
        // but has no related endpoint pair. Each half alone leaves the singleton standing.
        let has_instance = (cut_unit.relation)(&cut_unit.first, &cut_unit.second);
        let law_holds = cut_unit.carrier.iter().all(|x| !(cut_unit.relation)(x, x));
        assert_eq!(has_instance, val_tt);
        assert_eq!(law_holds, !val_tt);
    }

    // All 16 binary relations on {false, true}, all 4 endpoint choices: every valid cut
    // has distinct endpoints, and there are 4 valid (relation, endpoints) combinations.
    let pairs = [(false, false), (false, true), (true, false), (true, true)];
    let mut valid_cuts = 0;
    for bits in product(&BOOLS, 4) {
        for a in BOOLS {
            for b in BOOLS {
                let table: BTreeMap<(bool, bool), bool> = pairs.iter().copied().zip(bits.iter().copied()).collect();
                let cut = ExhibitedCut {
                    carrier: vec![false, true],
                    relation: Box::new(move |x, y| table[&(*x, *y)]),
                    first: a,
                    second: b,
                };
                if cut.is_valid() {
                    assert_ne!(cut.first, cut.second);
                    valid_cuts += 1;
                }
            }
        }
    }
    assert_eq!(valid_cuts, 4);
}

#[test]
fn test_orientations_quotient_law_and_arity_tiebreaker() {
    let f_cut = forward_cut_bool();
    let r_cut = reverse_cut_bool();
    assert!(f_cut.is_valid());
    assert!(r_cut.is_valid());
    assert_ne!(f_cut.first, r_cut.first);

    // All 4 maps q : Bool -> {0, 1}: the pushed-forward relation is irreflexive on the
    // target exactly when q keeps the two endpoints of the forward cut apart.
    for q_false in [0i64, 1] {
        for q_true in [0i64, 1] {
            let q = |b: bool| if b { q_true } else { q_false };
            let pushed_rel = |u: i64, v: i64| {
                BOOLS
                    .iter()
                    .any(|&x| BOOLS.iter().any(|&y| (f_cut.relation)(&x, &y) && q(x) == u && q(y) == v))
            };
            let target_irreflexive = [0i64, 1].iter().all(|&w| !pushed_rel(w, w));
            if target_irreflexive {
                assert_ne!(q(f_cut.first), q(f_cut.second));
            } else {
                assert_eq!(q(f_cut.first), q(f_cut.second));
            }
        }
    }

    // The item cost ties the two responses; the declared arity cost orders them.
    assert_eq!(
        separation_item_cost(SeparationResponse::UnaryMark),
        separation_item_cost(SeparationResponse::BinaryLink)
    );
    assert!(
        separation_arity_cost(SeparationResponse::UnaryMark)
            < separation_arity_cost(SeparationResponse::BinaryLink)
    );
}

// ---- DER-31 (GenerativeHistoryCompression) ----

type LPath = GeneratedPath<&'static str>;

fn single(e: &TypedEdge<&'static str>) -> LPath {
    path_cons(e, &path_nil(e.dst)).expect("single edge path")
}

fn der31_edges() -> [TypedEdge<&'static str>; 4] {
    [edge(0, 1, "a"), edge(0, 1, "b"), edge(1, 2, "c"), edge(2, 3, "d")]
}

/// One instance each of: unit and associativity of path composition, replay of a
/// path's own events, event lists under composition, and an additive fold under
/// composition. (Python's comment also named fold uniqueness; nothing checks it.)
#[test]
fn test_path_category_laws_and_partial_replay() {
    let [e01_a, _e01_b, e12_c, e23_d] = der31_edges();
    let p = single(&e01_a);
    let q = single(&e12_c);
    let r = single(&e23_d);

    assert_eq!(path_comp(&path_nil(0), &p).unwrap(), p);
    assert_eq!(path_comp(&p, &path_nil(1)).unwrap(), p);
    let pq = path_comp(&p, &q).unwrap();
    let qr = path_comp(&q, &r).unwrap();
    assert_eq!(path_comp(&pq, &r).unwrap(), path_comp(&p, &qr).unwrap());

    let step_fn = |s: &i64, ev: &&'static str| -> Option<i64> {
        match (*s, *ev) {
            (0, "a") | (0, "b") => Some(1),
            (1, "c") => Some(2),
            (2, "d") => Some(3),
            _ => None,
        }
    };
    let pqr = path_comp(&pq, &r).unwrap();
    assert_eq!(partial_replay(&step_fn, &transition_events(&pqr), 0), Some(3));
    let mut joined = transition_events(&p);
    joined.extend(transition_events(&q));
    assert_eq!(transition_events(&pq), joined);

    let weight = |e: &TypedEdge<&'static str>| -> i64 {
        match e.label {
            "a" | "b" => 2,
            "c" => 5,
            "d" => 7,
            other => panic!("no weight for {other}"),
        }
    };
    let fold_val = |path: &LPath| path_fold(&|_x| 0i64, &|u, v| u + v, &weight, path);
    assert_eq!(fold_val(&pq), fold_val(&p) + fold_val(&q));
    assert_eq!(fold_val(&pq), 7);
}

#[derive(Debug, PartialEq)]
enum Answer {
    Len(usize),
    Endpoints(i64, i64),
    Labels(Vec<&'static str>),
}

/// On an 8-path candidate set: the length/endpoint questions identify the parallel
/// edges `a` and `b` (also after composing with `c`), a label-reading question
/// separates them, vertex boundaries telescope on one 3-edge path, and the classes
/// under the length/endpoint questions compose compatibly on the listed instances.
/// Associativity of the class composition is not checked (Python's comment named it).
#[test]
fn test_contextual_equivalence_quotient_and_telescoping_boundary() {
    let [e01_a, e01_b, e12_c, e23_d] = der31_edges();
    let p_a = single(&e01_a);
    let p_b = single(&e01_b);
    let q_c = single(&e12_c);
    let pa_qc = path_comp(&p_a, &q_c).unwrap();
    let pb_qc = path_comp(&p_b, &q_c).unwrap();
    let all_paths: Vec<LPath> = vec![
        path_nil(0),
        path_nil(1),
        path_nil(2),
        p_a.clone(),
        p_b.clone(),
        q_c.clone(),
        pa_qc.clone(),
        pb_qc.clone(),
    ];
    let ask_len = |q_kind: &&'static str, path: &LPath| {
        if *q_kind == "len" {
            Answer::Len(path.edges.len())
        } else {
            Answer::Endpoints(path.src, path.dst)
        }
    };
    let questions = |_x: i64, _y: i64| vec!["len", "endpoints"];

    assert!(context_eq(&ask_len, &questions, &all_paths, &p_a, &p_b));
    assert!(context_eq(&ask_len, &questions, &all_paths, &pa_qc, &pb_qc));

    // Control: a question that reads the label sequence separates p_a and p_b.
    let ask_exact = |_q: &&'static str, path: &LPath| Answer::Labels(transition_events(path));
    assert!(!context_eq(&ask_exact, &questions, &all_paths, &p_a, &p_b));

    // Vertex boundary of a path 0 -> 3 is (+1 at 3, -1 at 0, 0 elsewhere); two parallel
    // paths have equal boundaries.
    let tail_d = single(&e23_d);
    let p_long = path_comp(&pa_qc, &tail_d).unwrap();
    let p_long_alt = path_comp(&pb_qc, &tail_d).unwrap();
    for v in 0..4i64 {
        let expected = i64::from(v == 3) - i64::from(v == 0);
        assert_eq!(vertex_boundary(&p_long, v), expected);
        assert_eq!(vertex_boundary(&p_long_alt, v) - vertex_boundary(&p_long, v), 0);
    }

    // Classes of candidate paths under context_eq, composed through representatives.
    let quot_class = |path: &LPath| -> Vec<LPath> {
        all_paths
            .iter()
            .filter(|cand| {
                cand.src == path.src
                    && cand.dst == path.dst
                    && context_eq(&ask_len, &questions, &all_paths, path, cand)
            })
            .cloned()
            .collect()
    };
    let compressed_comp =
        |cls1: &[LPath], cls2: &[LPath]| quot_class(&path_comp(&cls1[0], &cls2[0]).expect("composable classes"));
    let compressed_ask = |q_kind: &'static str, cls: &[LPath]| ask_len(&q_kind, &cls[0]);

    let c_pa = quot_class(&p_a);
    let c_pb = quot_class(&p_b);
    let c_qc = quot_class(&q_c);
    let c_id0 = quot_class(&path_nil(0));
    let c_id1 = quot_class(&path_nil(1));
    assert_eq!(c_pa, c_pb);
    assert_eq!(c_pa.len(), 2);
    assert_eq!(compressed_comp(&c_id0, &c_pa), c_pa);
    assert_eq!(compressed_comp(&c_pa, &c_id1), c_pa);
    assert_eq!(compressed_comp(&c_pa, &c_qc), compressed_comp(&c_pb, &c_qc));
    for q_k in ["len", "endpoints"] {
        assert_eq!(compressed_ask(q_k, &c_pa), ask_len(&q_k, &p_b));
    }

    // One candidate relation (the identity plus p_a ~ p_b in both directions) is
    // contained in context_eq. Python's comment described this as the "greatest
    // congruence" statement; only this single relation is checked.
    let mut cand_rel: Vec<(LPath, LPath)> = vec![(p_a.clone(), p_b.clone()), (p_b.clone(), p_a.clone())];
    cand_rel.extend(all_paths.iter().map(|pth| (pth.clone(), pth.clone())));
    for (u_p, v_p) in &cand_rel {
        if u_p.src == v_p.src && u_p.dst == v_p.dst {
            assert!(context_eq(&ask_len, &questions, &all_paths, u_p, v_p));
        }
    }
}

// ---- DER-32 (GenesisConstruction) ----

#[test]
fn test_accepted_replay_commutation_refusal_and_literal_root() {
    fn src_step(state: &i64, ev: &String) -> Option<i64> {
        match ev.as_str() {
            "supply:<>" => Some(*state),
            "inc" if *state < 4 => Some(state + 1),
            "double" if state * 2 <= 4 => Some(state * 2),
            _ => None,
        }
    }
    // Target representation: states scaled by 10, events prefixed with "T_".
    let state_map = |s: i64| s * 10;
    let event_map = |e: &String| format!("T_{e}");
    let tgt_step = |ts: &i64, te: &String| -> Option<i64> { src_step(&(ts / 10), &te[2..].to_string()).map(state_map) };

    let events_ok = strings(&["inc", "double", "inc"]);
    let events_fail = strings(&["inc", "double", "double", "inc"]);

    // An accepted replay yields a typed path with the same events and the same end state.
    assert_eq!(partial_replay(&src_step, &events_ok, 0), Some(3));
    let typed_path = construct_typed_history_from_replay(&src_step, &events_ok, 0).expect("typed history");
    assert_eq!(transition_events(&typed_path), events_ok);
    assert_eq!(partial_replay(&src_step, &transition_events(&typed_path), 0), Some(3));

    // Replay commutes with the representation on an accepted, a refused and an empty word.
    assert_eq!(partial_replay(&src_step, &events_fail, 0), None);
    for evs in [events_ok.clone(), events_fail.clone(), Vec::new()] {
        let src_out = partial_replay(&src_step, &evs, 0);
        let mapped: Vec<String> = evs.iter().map(event_map).collect();
        let tgt_out = partial_replay(&tgt_step, &mapped, state_map(0));
        assert_eq!(tgt_out, src_out.map(state_map));
        assert_eq!(tgt_out.is_none(), src_out.is_none());
    }

    // Rooting prepends the literal-root supply event and leaves the replay result as is.
    let supply_fn = |s: &str| format!("supply:{s}");
    let r_path = rooted_history(&src_step, &supply_fn, &typed_path).expect("rooted history");
    let mut rooted_events = strings(&["supply:<>"]);
    rooted_events.extend(events_ok.iter().cloned());
    assert_eq!(transition_events(&r_path), rooted_events);
    assert_eq!(partial_replay(&src_step, &rooted_events, 0), partial_replay(&src_step, &events_ok, 0));

    // Control: a supply event that moves the start state is refused.
    assert!(rooted_history(&src_step, &|_s: &str| "inc".to_string(), &typed_path).is_err());
}

// ---- DER-34 (FiniteDistinction) ----

/// Sharp chain of size m, for m in 2..=7: the class count of R_k is 2 + k up to
/// k = m - 2, stays at m after that, and (0, 1) is first separated by 0^(m-2).
#[test]
fn test_sharp_chain_pigeonhole_bound_and_shortest_separating_word() {
    for m in 2i64..8 {
        let obs = |s: i64| sharp_observe(m, s);
        let upd = |s: i64, sym: i64| sharp_update(m, s, sym);
        let alphabet = [0i64];
        let states: Vec<i64> = (0..m).collect();

        let w_sep = vec![0i64; (m - 2) as usize];
        assert_eq!(run_word(&upd, 0, &w_sep), m - 2);
        assert_eq!(run_word(&upd, 1, &w_sep), m - 1);
        assert_eq!(obs(run_word(&upd, 0, &w_sep)), 0);
        assert_eq!(obs(run_word(&upd, 1, &w_sep)), 1);

        for k in 0..(m - 1) {
            let classes =
                compute_partition_classes(&states, &|x, y| wd2_related(&obs, &upd, &alphabet, k as usize, x, y));
            assert_eq!(classes.len() as i64, 2 + k);
        }
        for extra in [1i64, 2] {
            let h = (m - 2 + extra) as usize;
            let classes_after =
                compute_partition_classes(&states, &|x, y| wd2_related(&obs, &upd, &alphabet, h, x, y));
            assert_eq!(classes_after.len() as i64, m);
        }

        if m >= 3 {
            let n_crit = (m - 3) as usize;
            assert!(wd2_related(&obs, &upd, &alphabet, n_crit, 0, 1));
            assert!(!wd2_related(&obs, &upd, &alphabet, n_crit + 1, 0, 1));
            let witness = find_shortest_separating_word(&obs, &upd, &alphabet, n_crit, 0, 1).unwrap();
            assert_eq!(witness, vec![0i64; n_crit + 1]);
        }
    }
}

#[test]
fn test_no_escape_congruence_factored_reports_and_minimal_quotient() {
    // 1. Parity on Z/6 with updates that always flip parity: R_n equals R_0 for n < 4.
    let obs_mod2 = |s: i64| s % 2;
    let upd_mod2 = |s: i64, sym: i64| (s + 2 * sym + 1) % 6;
    for n in 0..4usize {
        for s in 0..6i64 {
            for t in 0..6i64 {
                assert_eq!(wd2_related(&obs_mod2, &upd_mod2, &[0, 1], n, s, t), obs_mod2(s) == obs_mod2(t));
            }
        }
    }

    // 2. Constant observation and identity update: states 0 and 1 stay related; a step
    // report built from observations agrees on them, a report that leaks the state does not.
    let obs_const = |_s: i64| 0i64;
    let upd_id = |s: i64, _sym: i64| s;
    for n in 0..4usize {
        assert!(wd2_related(&obs_const, &upd_id, &[0], n, 0, 1));
    }
    let factored_rep = |x: i64, sym: i64| (obs_const(x), sym, obs_const(upd_id(x, sym)));
    let unfactored_rep = |x: i64, _sym: i64| x;
    assert_eq!(report_trace(&upd_id, &factored_rep, 0, &[0, 0]), report_trace(&upd_id, &factored_rep, 1, &[0, 0]));
    assert_ne!(report_trace(&upd_id, &unfactored_rep, 0, &[0]), report_trace(&upd_id, &unfactored_rep, 1, &[0]));

    // 3. Parity on Z/4 with the +1 update: the horizon-3 classes are {0, 2} and {1, 3}.
    let states = [0i64, 1, 2, 3];
    let upd_mod4 = |x: i64, a: i64| (x + a) % 4;
    let min_classes = compute_partition_classes(&states, &|s, t| wd2_related(&obs_mod2, &upd_mod4, &[1], 3, s, t));
    assert_eq!(min_classes, vec![vec![0, 2], vec![1, 3]]);
}

// ---- DER-35 (RelationalRetention) ----

#[test]
fn test_bisimulation_stabilization_and_branching_distinction() {
    // Left gadget: 0 -a-> 1, 1 -b-> 2 (report 1), 1 -c-> 3 (report 2).
    // Right gadget: 4 -a-> 5, 4 -a-> 6, 5 -b-> 7 (report 1), 6 -c-> 8 (report 2).
    let states: Vec<i64> = (0..9).collect();
    let labels = ["a", "b", "c"];
    let edges: BTreeSet<(&str, i64, i64)> =
        [("a", 0, 1), ("b", 1, 2), ("c", 1, 3), ("a", 4, 5), ("a", 4, 6), ("b", 5, 7), ("c", 6, 8)]
            .into_iter()
            .collect();
    let reports = [0i64, 0, 1, 2, 0, 0, 0, 1, 2];
    let step_rel = |lbl: &str, x: i64, y: i64| edges.contains(&(lbl, x, y));
    let report_fn = |x: i64| reports[x as usize];

    // (0, 4) survives depths 0 and 1 and is separated at depth 2, where the
    // approximation stops changing and is a bisimulation.
    let r0 = approximation_rel(&states, &labels, &step_rel, &report_fn, 0);
    let r1 = approximation_rel(&states, &labels, &step_rel, &report_fn, 1);
    let r2 = approximation_rel(&states, &labels, &step_rel, &report_fn, 2);
    let r3 = approximation_rel(&states, &labels, &step_rel, &report_fn, 3);

    assert!(r0.contains(&(0, 4)));
    assert!(r1.contains(&(0, 4)));
    assert!(!r2.contains(&(0, 4)));
    assert_eq!(r2, r3);
    assert!(is_bisimulation(&states, &labels, &step_rel, &report_fn, &r2));
    assert!(r2.contains(&(2, 7)));
    assert!(r2.contains(&(3, 8)));
}

#[test]
fn test_acyclic_reachability_and_swapping_symmetry() {
    let states = [0i64, 1, 2];
    let dag_edges: PairSet = [(0, 1), (1, 2)].into_iter().collect();
    let reach_dag = reach_closure(&states, &|x, y| dag_edges.contains(&(x, y)));
    assert!(states.iter().all(|&x| !reach_dag.contains(&(x, x))));

    // Adding the back edge (2, 0) puts (0, 0) in the transitive closure.
    let cyc_edges: PairSet = [(0, 1), (1, 2), (2, 0)].into_iter().collect();
    let reach_cyc = reach_closure(&states, &|x, y| cyc_edges.contains(&(x, y)));
    assert!(reach_cyc.contains(&(0, 0)));

    // Truth table over the two order bits of a swapped pair: asymmetric and invariant
    // under the swap leaves neither bit set. (Python also built the swap map itself but
    // never used it; only this truth table is checked.)
    for order_01 in BOOLS {
        for order_10 in BOOLS {
            let asym = !(order_01 && order_10);
            let swap_inv = (!order_01 || order_10) && (!order_10 || order_01);
            if asym && swap_inv {
                assert!(!order_01);
                assert!(!order_10);
            }
        }
    }
}

// ---- DER-36 (RetentionChoices) ----

#[test]
fn test_packet_projections_and_nontransitive_tolerance_countermodel() {
    let pkt: RetentionPacket<(), &'static str, &'static str> = assemble_packet(
        |_i: &(), x: &&'static str| *x,
        |x: &&'static str| *x,
        |a: &&'static str, b: &&'static str| nontransitive_tolerance_three(a, b),
    );
    assert_eq!(run_packet(&*pkt.update, &[(), ()], "a"), "a");

    // The depth-3 approximation is reflexive and relates a~b and b~c but not a~c.
    for x in ["a", "b", "c"] {
        assert!(forward_approximation_packet(&pkt, &[()], 3, &x, &x));
    }
    assert!(forward_approximation_packet(&pkt, &[()], 3, &"a", &"b"));
    assert!(forward_approximation_packet(&pkt, &[()], 3, &"b", &"c"));
    assert!(!forward_approximation_packet(&pkt, &[()], 3, &"a", &"c"));

    // With an equivalence tolerance ({0, 1} against {2}) the states 0 and 1 are related
    // while the raw readout still differs on them.
    let pkt_eq: RetentionPacket<(), i64, i64> =
        assemble_packet(|_i: &(), x: &i64| *x, |x: &i64| *x, |o1: &i64, o2: &i64| (*o1 < 2) == (*o2 < 2));
    assert!(forward_approximation_packet(&pkt_eq, &[()], 2, &0, &1));
    assert_ne!((pkt_eq.readout)(&0), (pkt_eq.readout)(&1));

    // The swap of two outputs has no fixed point. (Python asserted this twice, once as
    // `all(...)` and once as a loop over the same two values; it is asserted once here.)
    let permute = |o: i64| 1 - o;
    assert!([0i64, 1].iter().all(|&o| permute(o) != o));
}

// ---- DER-37 (Source25PairTransport) ----

/// One collapsing map on 4 vertices: the incidence-matrix push equals the fibre sum at
/// all 16 target entries. One 5-change trace: executions with the two push functions
/// are equal, the additions are counted, and a later refused change makes the run `None`.
#[test]
fn test_matrix_push_equals_fiber_push_and_paid_trace_preservation() {
    let vertices = [0i64, 1, 2, 3];
    let q_collapse = |v: i64| identification_map(1, 2, v);
    let table = |x: i64, y: i64| if (x + y) % 2 == 0 { (x + 1) * (y + 2) } else { x };
    for i in 0..4i64 {
        for j in 0..4i64 {
            assert_eq!(
                matrix_push(&vertices, &q_collapse, &table, i, j),
                fiber_push(&vertices, &q_collapse, &table, i, j)
            );
        }
    }

    let init = Source25State {
        n: 3,
        r_mat: vec![vec![0, 2, 1], vec![1, 0, 3], vec![0, 1, 1]],
        s_mat: vec![vec![1, 0, 1], vec![0, 2, 0], vec![1, 1, 0]],
        filled: vec![(0, 1, 2)],
    };
    let source_step = |st: &Source25State, ch: &Change| source25_step_with(fiber_push, st, ch);
    let native_step = |st: &Source25State, ch: &Change| source25_step_with(matrix_push, st, ch);

    let valid_trace = vec![
        Change::AddTerm,
        Change::AddAssertion(Rel25::R, 0, 3),
        Change::Fill(0, 2, 3),
        Change::Remove(Rel25::R, 0, 1),
        Change::Identify(1, 2),
    ];
    let exec_src = source25_execute(&source_step, &init, &valid_trace).expect("accepted trace");
    let exec_nat = source25_execute(&native_step, &init, &valid_trace).expect("accepted trace");
    assert_eq!(exec_nat, exec_src);
    assert_eq!(exec_src.term_additions, 1);
    assert_eq!(exec_src.assertion_additions, 1);
    assert_eq!(exec_src.states.len(), valid_trace.len() + 1);
    assert_eq!(exec_src.occurrences, valid_trace);
    assert_eq!(exec_src.states.last(), Some(&exec_src.final_state));

    // A refused change (removing an S assertion whose count is 0) aborts the whole run.
    assert_eq!(exec_src.final_state.s(0, 2), 0);
    let mut refused_trace = valid_trace.clone();
    refused_trace.push(Change::Remove(Rel25::S, 0, 2));
    assert!(source25_execute(&source_step, &init, &refused_trace).is_none());
    assert!(source25_execute(&native_step, &init, &refused_trace).is_none());
}

// ---- DER-38 (CochainTransport) ----

/// Single integer instances of: repair found by search, its image under a scaling
/// chain map, a composed square, a retraction, and a homotopy formula on one closed
/// and one non-closed element.
#[test]
fn test_repair_transport_composed_square_retraction_and_homotopy() {
    type V2 = (i64, i64);
    type V3 = (i64, i64, i64);
    let add = |x: V2, y: V2| (x.0 + y.0, x.1 + y.1);
    let d = |r: i64| (r, -r);
    let r_cands: Vec<i64> = (-5..6).collect();
    let wide_cands: Vec<i64> = (-10..11).collect();

    let x: V2 = (2, 3);
    let y = add(x, d(4));
    assert_eq!(y, (6, -1));
    assert_eq!(cochain_repairs(&add, &d, &r_cands, x, y), Some(4));

    // 1. Chain map f0(r) = 2r, f1(u, v) = (2u, 2v) carries the repair 4 to the repair 8.
    let f0 = |r: i64| 2 * r;
    let f1 = |u: V2| (2 * u.0, 2 * u.1);
    assert_eq!(f1(y), add(f1(x), d(f0(4))));
    assert_eq!(cochain_repairs(&add, &d, &wide_cands, f1(x), f1(y)), Some(8));

    // 2. Composed square with a second scaling map.
    let g0 = |r: i64| 3 * r;
    let g1 = |u: V2| (3 * u.0, 3 * u.1);
    for a in -4..5i64 {
        assert_eq!(g1(f1(d(a))), d(g0(f0(a))));
    }

    // 3. Retraction: a repair found upstairs repairs downstairs after projecting.
    let up = |u: V2| -> V3 { (u.0, u.1, 0) };
    let down1 = |w: V3| -> V2 { (w.0, w.1) };
    let add3 = |a: V3, b: V3| (a.0 + b.0, a.1 + b.1, a.2 + b.2);
    let d3 = |r: i64| -> V3 { (r, -r, 0) };
    let r_up = cochain_repairs(&add3, &d3, &r_cands, up(x), up(y)).expect("repair upstairs");
    assert_eq!(down1(up(y)), add(down1(up(x)), d(r_up)));

    // 4. left(c) = right(c) + d0(h1(c)) + h2(d1(c)): a repair exists for a closed c.
    let d0 = |r: i64| (r, -r);
    let d1 = |c: V2| c.0 + c.1;
    let h1 = |c: V2| c.0;
    let h2 = |z: i64| (0, z);
    let right = |c: V2| c;
    let left = |c: V2| add(right(c), add(d0(h1(c)), h2(d1(c))));

    let c_closed: V2 = (3, -3);
    assert_eq!(d1(c_closed), 0);
    assert!(cochain_repairs(&add, &d0, &r_cands, right(c_closed), left(c_closed)).is_some());

    // Control: for the non-closed (3, 2) no candidate in -5..=5 repairs.
    let c_open: V2 = (3, 2);
    assert_ne!(d1(c_open), 0);
    assert!(cochain_repairs(&add, &d0, &r_cands, right(c_open), left(c_open)).is_none());
}

// ---- DER-39 (BehavioralQuotient) ----

/// A 6-state cycle observed mod 3: 2 classes at depth 0, the 3 classes {0,3}, {1,4},
/// {2,5} at depths 1 and 2, and distinct classes are separated by a word of length <= 1.
/// (The test name is kept from Python; no comparison map to another quotient is built.)
#[test]
fn test_behavioral_quotient_stabilization_and_comparison_universality() {
    let states: Vec<i64> = (0..6).collect();
    let contexts = ["step", "stay"];
    let action = |c: &&str, s: i64| if *c == "step" { (s + 1) % 6 } else { s };
    let observe = |s: i64| i64::from(s % 3 == 0);

    let classes_at =
        |depth: usize| compute_partition_classes(&states, &|x, y| bq_bounded_eq(&action, &observe, &contexts, depth, x, y));
    let c0 = classes_at(0);
    let c1 = classes_at(1);
    let c2 = classes_at(2);
    assert_eq!(c0.len(), 2);
    assert_eq!(c1, vec![vec![0, 3], vec![1, 4], vec![2, 5]]);
    assert_eq!(c1, c2);

    for pair in combinations(&c1, 2) {
        assert!(!bq_bounded_eq(&action, &observe, &contexts, 1, pair[0][0], pair[1][0]));
    }
}

// ---- DER-40 (ContextReflection) ----

#[test]
fn test_congruence_closure_initiality_and_reflecting_unit_obstruction() {
    let cm = build_three_countermodel();
    // left ~ middle (equal reports), but their images under the context are not related.
    assert!(cm.rel("left", "middle"));
    assert!(!cm.rel((cm.act)(&(), "left"), (cm.act)(&(), "middle")));
    assert!(!cm.is_congruent());

    // The closure is congruent and relates all 9 pairs.
    let refl_cm = context_reflection_closure(&cm);
    assert!(refl_cm.is_congruent());
    assert_eq!(refl_cm.rel_pairs.len(), 9);
    assert!(refl_cm.rel_pairs.contains(&("left", "right")));
    assert!(!cm.rel_pairs.contains(&("left", "right")));

    // Python: a loop `for rel_size in range(1, 10)` that repeated the two membership
    // assertions above nine times. Executed version of what its comment described:
    // enumerate all 16 relations on the carrier that contain the report kernel; each
    // one that is closed under the context action relates left and right, which the
    // report kernel does not. So no action-closed extension reflects the report kernel.
    let all_pairs: Vec<(Name, Name)> =
        cm.carrier.iter().flat_map(|&x| cm.carrier.iter().map(move |&y| (x, y))).collect();
    let extra: Vec<(Name, Name)> = all_pairs.iter().copied().filter(|p| !cm.rel_pairs.contains(p)).collect();
    assert_eq!(extra.len(), 4);
    let mut congruent_supersets = 0;
    for choice in product(&BOOLS, extra.len()) {
        let mut rel_pairs = cm.rel_pairs.clone();
        for (pair, keep) in extra.iter().zip(&choice) {
            if *keep {
                rel_pairs.insert(*pair);
            }
        }
        let candidate = ContextSystem { rel_pairs, ..cm.clone() };
        if candidate.is_congruent() {
            congruent_supersets += 1;
            assert!(candidate.rel("left", "right"));
        }
    }
    assert!(congruent_supersets >= 1);
}

// ---- DER-41 (FaithfulRepresentation) ----

/// Small instances only. Parts 1 and the "exhausted target" line evaluate fixed
/// predicates (one with a witness, one constant-false); they illustrate the named Lean
/// statements and check nothing beyond those evaluations.
#[test]
fn test_transport_coverage_fair_search_interleaving_and_guarded_reentry() {
    // 1. A source predicate with a witness next to a target predicate with none.
    let accepts_s = |b: bool| b;
    let accepts_t = |_b: bool| false;
    assert!(BOOLS.iter().any(|&b| accepts_s(b)));
    assert!(!BOOLS.iter().any(|&b| accepts_t(b)));

    // 1b. Three systems with certificates p+1, 2(p+1), 6(p+1) and scaling maps between
    // them: mapped certificates are accepted, and the last system has one certificate
    // below 30 for each p in 0..4.
    let sys_s0 = |p: i64, w: i64| w == p + 1;
    let sys_s1 = |p: i64, w: i64| w == 2 * (p + 1);
    let sys_s2 = |p: i64, w: i64| w == 6 * (p + 1);
    let map_w01 = |_p: i64, w: i64| 2 * w;
    let map_w12 = |_p: i64, w: i64| 3 * w;
    let map_w02 = |p: i64, w: i64| map_w12(p, map_w01(p, w));
    for p_val in 0..4i64 {
        let w0 = p_val + 1;
        assert!(sys_s0(p_val, w0));
        assert!(sys_s1(p_val, map_w01(p_val, w0)));
        assert!(sys_s2(p_val, map_w02(p_val, w0)));
        let certs: Vec<i64> = (0..30).filter(|&w| sys_s2(p_val, w)).collect();
        assert_eq!(certs, vec![6 * (p_val + 1)]);
    }

    // A target that accepts nothing accepts no mapped certificate.
    let unsolved_tgt = |_p: i64, _w: i64| false;
    assert!(!(0..10i64).any(|w| unsolved_tgt(0, map_w01(0, w))));

    // An ambient point satisfies the predicate while the realized image {false} does not.
    let realize = |_w: bool| false;
    let good_ambient = |y: bool| y;
    assert!(BOOLS.iter().any(|&y| good_ambient(y)));
    assert!(!BOOLS.iter().any(|&w| good_ambient(realize(w))));

    // 2. Scanning an enumeration prefix finds 7 once the prefix has length 8, not before.
    let accept_7 = |w: i64| w == 7;
    assert_eq!(scan_list(&accept_7, &enumeration_prefix(&|i| i, 7)), None);
    assert_eq!(scan_list(&accept_7, &enumeration_prefix(&|i| i, 8)), Some(7));

    // 3. Interleaving keeps every canonical item and at most doubles the canonical length.
    let proposal_lists: [&[i64]; 3] = [&[], &[10], &[10, 20, 30, 40]];
    let canonical_lists: [&[i64]; 3] = [&[], &[1], &[1, 2, 3]];
    for proposals in proposal_lists {
        for canonical in canonical_lists {
            let merged = interleave_lists(proposals, canonical);
            for w in canonical {
                assert!(merged.contains(w));
            }
            assert!(merged.len() <= 2 * canonical.len());
        }
    }

    // 4. Guarded steps: same anchor and ceiling, spend up by one, within the ceiling.
    let anchor = |problem: &str| AnchorRecord {
        problem: problem.to_string(),
        assumptions: strings(&["A1"]),
        authorization: strings(&["Auth1"]),
        witness_root: "root1".to_string(),
    };
    let frame = |a: &AnchorRecord, spent: i64, ceiling: i64| GuardedFrame { anchor: a.clone(), spent, ceiling };
    let (anc1, anc2) = (anchor("P1"), anchor("P2"));
    let f0 = frame(&anc1, 1, 4);
    let f1 = frame(&anc1, 2, 4);
    let f2 = frame(&anc1, 3, 4);
    let f_bad_anc = frame(&anc2, 2, 4);
    let f_bad_reset = frame(&anc1, 1, 4);
    let f_over_ceil = frame(&anc1, 5, 4);

    assert!(is_guarded_step(&f0, &f1));
    assert!(is_guarded_step(&f1, &f2));
    assert!(f0.spent < f2.spent);
    assert!(!is_guarded_step(&f0, &f_bad_anc));
    assert!(!is_guarded_step(&f1, &f_bad_reset));
    assert!(!is_guarded_step(&frame(&anc1, 4, 4), &f_over_ceil));
}

// ---- DER-42 (GuardedHistoryCoherence) ----

#[test]
fn test_count_kernel_swap_asymmetry_and_cochain_move_invariance() {
    // 1. Add-then-remove from 0 is accepted; remove-then-add from 0 is refused.
    assert_eq!(ghc_run(&count_step, 0, &[true, false]), Some(0));
    assert_eq!(ghc_run(&count_step, 0, &[false, true]), None);

    // 2. Whenever pre + [remove, add] + post is accepted, pre + [add, remove] + post is
    // accepted with the same result (start counts 0..3, pre and post of length 2).
    for c0 in 0..3i64 {
        for pre in product(&BOOLS, 2) {
            for post in product(&BOOLS, 2) {
                let word = |mid: [bool; 2]| -> Vec<bool> {
                    pre.iter().copied().chain(mid).chain(post.iter().copied()).collect()
                };
                if let Some(res_before) = ghc_run(&count_step, c0, &word([false, true])) {
                    assert_eq!(ghc_run(&count_step, c0, &word([true, false])), Some(res_before));
                }
            }
        }
    }

    // 3. An antisymmetric edge cochain on a triangle: inserting or deleting a backtrack
    // and replacing two sides by the third keep the total of a closed word.
    let phi = |e: &&str| -> i64 {
        match *e {
            "e01" => 3,
            "e10" => -3,
            "e12" => 5,
            "e21" => -5,
            "e02" => 8,
            "e20" => -8,
            other => panic!("unknown edge {other}"),
        }
    };
    let rev = [("e01", "e10"), ("e10", "e01"), ("e12", "e21"), ("e21", "e12"), ("e02", "e20"), ("e20", "e02")];
    for (e, re) in rev {
        assert_eq!(phi(&re), -phi(&e));
    }

    let w0 = vec!["e01", "e12", "e20"];
    let w1 = vec!["e01", "e12", "e12", "e21", "e20"];
    let w2 = vec!["e02", "e20"];
    let w3: Vec<&str> = Vec::new();
    for w in [&w1, &w2, &w3] {
        assert_eq!(cochain_total(&phi, w), cochain_total(&phi, &w0));
    }
    assert_eq!(cochain_total(&phi, &w0), 0);
}

// ---- DER-43 (ObserverDescent) ----

#[test]
fn test_pointwise_union_gluing_and_constrained_bool_countermodel() {
    let points = BOOLS;
    let contexts = BOOLS;
    fn singleton_member(i: bool, x: bool) -> bool {
        i == x
    }
    fn opposite_local(i: bool, _x: bool) -> bool {
        i
    }
    fn owner(x: bool) -> bool {
        x
    }

    // The two singleton sections are compatible (they have no common point).
    assert!(sections_compatible(&points, &contexts, &singleton_member, &opposite_local));

    // The union report restricts to both sections and is the identity on Bool.
    let u_rep = union_report(owner, opposite_local);
    assert!(global_restricts(&points, &contexts, &singleton_member, &opposite_local, &u_rep));
    assert_eq!((u_rep(false), u_rep(true)), (false, true));

    // Among the 4 global functions Bool -> Bool: one restricts to the sections; none
    // that is constant does.
    let admissible_const = |g: &dyn Fn(bool) -> bool| g(false) == g(true);
    assert!(!admissible_const(&u_rep));
    let mut restricting_unrestricted = 0;
    let mut restricting_const = 0;
    for b0 in BOOLS {
        for b1 in BOOLS {
            let g_cand = move |x: bool| if x { b1 } else { b0 };
            let restricts = global_restricts(&points, &contexts, &singleton_member, &opposite_local, &g_cand);
            assert!(!(admissible_const(&g_cand) && restricts));
            if restricts {
                restricting_unrestricted += 1;
                if admissible_const(&g_cand) {
                    restricting_const += 1;
                }
            }
        }
    }
    assert_eq!(restricting_unrestricted, 1);
    assert_eq!(restricting_const, 0);
}

// ---- DER-44 (OriginalGenesisObserver) ----

#[test]
fn test_six_field_adapter_o1_o2_invariance_and_forgotten_history_countermodel() {
    fn toggle(_d: &(), s: bool) -> bool {
        !s
    }
    fn keep(_d: &(), s: bool) -> bool {
        s
    }
    fn ident_profile(s: bool) -> bool {
        s
    }
    fn const_false_profile(_s: bool) -> bool {
        false
    }
    fn identity_context(_c: &(), w: &[()]) -> Word {
        w.to_vec()
    }
    fn term_unresolved(_g: &()) -> &'static str {
        "unresolved"
    }
    fn term_discharged(_g: &()) -> &'static str {
        "discharged"
    }
    fn term_refused(_g: &()) -> &'static str {
        "refused"
    }

    let obs_id_ctx = GenesisObserver {
        initial: false,
        update: toggle,
        profile: ident_profile,
        context: identity_context,
        terminal: term_unresolved,
    };
    let obs_forgotten_ctx = GenesisObserver {
        initial: false,
        update: toggle,
        profile: ident_profile,
        context: forgotten_history_context,
        terminal: term_discharged,
    };
    let histories: Vec<Word> = vec![vec![], vec![()], vec![(), ()], vec![(), (), ()]];

    // 1. The adapter leaves evaluator and policy empty, and the fields recovered from it
    // give the same reached states and profiles on the four histories.
    let layers = adapt_original_observer(&obs_id_ctx);
    assert!(layers.evaluator.is_none());
    assert!(layers.policy.is_none());
    let recovered = recover_original_fields(&layers);
    for w in &histories {
        assert_eq!((layers.history_reaccess)(w), observer_reached(&obs_id_ctx, w));
        assert_eq!((layers.presentation_report)(w), observer_history_profile(&obs_id_ctx, w));
        assert_eq!(observer_history_profile(&recovered, w), observer_history_profile(&obs_id_ctx, w));
    }
    assert_eq!((recovered.terminal)(&()), (obs_id_ctx.terminal)(&()));

    // 2. Updating along w1 ++ w2 equals updating along w1 and then w2 (one instance).
    let (w1, w2): (Word, Word) = (vec![(), ()], vec![()]);
    let w12: Word = w1.iter().chain(&w2).copied().collect();
    assert_eq!(
        history_update(obs_id_ctx.update, &w12, false),
        history_update(obs_id_ctx.update, &w2, history_update(obs_id_ctx.update, &w1, false))
    );

    // 3. The parity observer separates the empty history from a one-step history. With
    // the forgetting context, the empty and the two-step history reach the same state
    // but their context images reach different states.
    assert_ne!(observer_history_profile(&obs_id_ctx, &[]), observer_history_profile(&obs_id_ctx, &[()]));
    assert_eq!(observer_reached(&obs_forgotten_ctx, &[]), observer_reached(&obs_forgotten_ctx, &[(), ()]));
    assert_ne!(
        observer_reached(&obs_forgotten_ctx, &(obs_forgotten_ctx.context)(&(), &[])),
        observer_reached(&obs_forgotten_ctx, &(obs_forgotten_ctx.context)(&(), &[(), ()]))
    );

    // 4. O1 and O2 as existence checks over the four histories.
    let satisfies_o1 = |obs: &GenesisObserver| {
        histories
            .iter()
            .any(|h1| histories.iter().any(|h2| observer_history_profile(obs, h1) != observer_history_profile(obs, h2)))
    };
    let satisfies_o2 = |obs: &GenesisObserver| {
        histories.iter().any(|h1| {
            histories.iter().any(|h2| {
                observer_reached(obs, h1) == observer_reached(obs, h2)
                    && observer_reached(obs, &(obs.context)(&(), h1)) != observer_reached(obs, &(obs.context)(&(), h2))
            })
        })
    };

    assert!(satisfies_o1(&obs_forgotten_ctx));
    assert!(satisfies_o2(&obs_forgotten_ctx));
    assert!(satisfies_o1(&obs_id_ctx));
    assert!(!satisfies_o2(&obs_id_ctx));

    // Replacing the terminal field changes that field and leaves O1 and O2 as they were.
    let obs_replaced_term = GenesisObserver { terminal: term_refused, ..obs_forgotten_ctx };
    assert_ne!((obs_replaced_term.terminal)(&()), (obs_forgotten_ctx.terminal)(&()));
    assert_eq!(satisfies_o1(&obs_replaced_term), satisfies_o1(&obs_forgotten_ctx));
    assert_eq!(satisfies_o2(&obs_replaced_term), satisfies_o2(&obs_forgotten_ctx));

    // A constant profile, or identity updates, each make O1 fail.
    let obs_const_prof = GenesisObserver { profile: const_false_profile, ..obs_id_ctx };
    let obs_id_upd = GenesisObserver { update: keep, ..obs_id_ctx };
    assert!(!satisfies_o1(&obs_const_prof));
    assert!(!satisfies_o1(&obs_id_upd));
}

// ---- DER-46 (PrimitiveContextFloor) ----

#[test]
fn test_plug_mask_recognition_and_vertex_cover_equivalence() {
    let carrier = [0i64, 1, 2, 3];
    let reqs = [(0i64, 1i64), (1, 2), (2, 3)];

    // Over all 16 sub-tuples of the carrier: masking then plugging restores the tuple,
    // a datum is recognized exactly when the tuple mentions it, and the tuple separates
    // all three required pairs exactly when it touches each of them.
    for r in 0..=carrier.len() {
        for tup in combinations(&carrier, r) {
            for d in carrier {
                let masked = mask_datum(d, &tup);
                assert_eq!(plug_context(d, &masked), tup);
                assert_eq!(recognizes_datum(&tup, d, &masked), tup.contains(&d));
            }
            let separates_all = reqs.iter().all(|&(a, b)| apart_by_tuple(&tup, a, b));
            let covers_all = reqs.iter().all(|(a, b)| tup.contains(a) || tup.contains(b));
            assert_eq!(separates_all, covers_all);
        }
    }

    assert!(!apart_by_tuple(&[], 0, 1));
    assert!(apart_by_tuple(&[1], 0, 1));
    assert!(!apart_by_tuple(&[1], 2, 3));
}

// ---- DER-52 (LocalCompatibility) ----

#[test]
fn test_constructive_decoder_bounds_circulation_and_frustrated_cycle() {
    // 1. On all 8 three-bit states the decoder of the complete observer lands in the
    // repair class of the state; flipping the third bit leaves the class.
    let all_3bit: Vec<Bits3> = product(&BOOLS, 3).into_iter().map(|v| (v[0], v[1], v[2])).collect();
    assert_eq!(all_3bit.len(), 8);
    for &x in &all_3bit {
        assert!(repair_class_3bit(x, binary_decoder_3bit(complete_observer_3bit(x))));
    }
    assert!(!repair_class_3bit((false, false, false), (false, false, true)));

    // An observer that drops coordinate 0 gives equal reports on two states in
    // different repair classes.
    let blind_obs = |x: Bits3| (x.1, x.2);
    assert_eq!(blind_obs((false, false, false)), blind_obs((true, false, false)));
    assert!(!repair_class_3bit((false, false, false), (true, false, false)));

    // 2. Integer absolute value on -5..=5: |a| <= b iff -b <= a <= b, and the triangle
    // inequality; three further triangle instances; and one two-point report bound.
    for a in -5..6i64 {
        for b in -5..6i64 {
            assert_eq!(iabs(a) <= b, -b <= a && a <= b);
            assert!(iabs(a + b) <= iabs(a) + iabs(b));
        }
    }
    for (u, v, w) in [(12i64, 9i64, 4i64), (-3, 2, 8), (5, 5, 5)] {
        let (eps1, eps2) = (iabs(u - v), iabs(v - w));
        assert!(iabs(u - w) <= eps1 + eps2);
    }
    let (u, v, delta) = (10i64, 2i64, 8i64);
    for rep in -5..16i64 {
        assert!(!(2 * iabs(u - rep) < delta && 2 * iabs(v - rep) < delta));
    }

    // 3. Two instances of the triangle circulation identity under a vertex shift.
    // Python also asserted the literal products 1*(-1)*1*1*(-1)*(-1) == -1 and
    // (-1)**6 == 1; those compare constants and are not ported.
    for (a, b, c, x, y, z) in [(2i64, -3i64, 5i64, 10i64, -4i64, 7i64), (0, 0, 0, 1, 2, 3)] {
        assert_eq!((a - (y - x)) + (b - (z - y)) + (c - (x - z)), a + b + c);
    }

    // 4. Three windows with one twisted comparison admit no global bit assignment; with
    // the twist removed they admit two.
    let global_frustrated: Vec<&Bits3> =
        all_3bit.iter().filter(|(x0, x1, x2)| x0 == x1 && x1 == x2 && x2 != x0).collect();
    assert!(global_frustrated.is_empty());
    let global_untwisted: Vec<&Bits3> =
        all_3bit.iter().filter(|(x0, x1, x2)| x0 == x1 && x1 == x2 && x2 == x0).collect();
    assert_eq!(global_untwisted.len(), 2);
}

// ---- DER-56 (BridgeObligationReductions) ----

/// Several of the blocks below are small arithmetic or truth-table checks whose ranges
/// are chosen so that the asserted relation holds; they illustrate the named Lean
/// statements on those ranges and do not go beyond them.
#[test]
fn test_status_lattice_and_all_five_bridge_reductions() {
    for s in STATUSES {
        assert!(status_rank(s) <= 2);
        assert_eq!(status_rank(s) == 2, s == Status::Discharged);
    }

    // All 3^5 status vectors: end-to-end iff controls run and nothing is control-only.
    let all_vecs = product(&STATUSES, 5);
    assert_eq!(all_vecs.len(), 243);
    for v in &all_vecs {
        let no_ctrl_only = v.iter().all(|&s| s != Status::ControlOnly);
        assert_eq!(end_to_end_5(v), controls_run_5(v) && no_ctrl_only);
    }

    // Two opposite orientations on Bool have equal symmetrized pair defect.
    let w1 = |u: bool, v: bool| !u && v;
    let w2 = |u: bool, v: bool| u && !v;
    assert_ne!(w1(false, true), w2(false, true));
    for u in BOOLS {
        for v in BOOLS {
            assert_eq!(wdp_pair_defect(&w1, u, v), wdp_pair_defect(&w2, u, v));
        }
    }

    // OWE-07: for all 4 self-maps of Bool, the state at step 2 already occurred at
    // step 0 or step 1.
    for f_false in BOOLS {
        for f_true in BOOLS {
            let step_b = move |b: bool| if b { f_true } else { f_false };
            for s0 in BOOLS {
                let s2 = iter_step(&step_b, 2, s0);
                assert!(s2 == iter_step(&step_b, 0, s0) || s2 == iter_step(&step_b, 1, s0));
            }
        }
    }

    // OWE-08: the sheet step has no 2-step fixed point; the trivial step returns after 2.
    // (Python also asserted the literal 3 * 3 + 1 == 10; not ported.)
    for p in STATES_2X2 {
        assert_ne!(step4_sheet(step4_sheet(p)), p);
        assert_eq!(step4_triv(step4_triv(p)), p);
    }

    // OWE-09: weights are recovered from the two calibration sums (integer identity on
    // a 9 x 9 grid).
    for w1_val in -4..5i64 {
        for w2_val in -4..5i64 {
            let c1 = w1_val + w2_val;
            let c2 = 2 * w1_val + w2_val;
            assert_eq!(w1_val, c2 - c1);
            assert_eq!(w2_val, 2 * c1 - c2);
        }
    }

    // OWE-13: integer order only. Distances taken from 2d+3 upward exceed 2d+2, and 1
    // does not; both hold by the choice of ranges.
    for d in 0..6i64 {
        for dist in (2 * d + 3)..(2 * d + 8) {
            assert!(dist > 2 * d + 2);
        }
        assert!(1 <= 2 * d + 2);
    }
}

#[test]
fn test_owe13_periodic_landmark_uniform_mutation_and_bounded_memory_reductions() {
    // 1. Landmarks with period s <= 2d + 2: offset and complement sum to s, one of them
    // is within d + 1, the offset alone repeats with period s, and (index, offset)
    // identifies the position among 0..15.
    for d in 0..4i64 {
        for s in 1..(2 * d + 3) {
            for i in 0..15i64 {
                let off = landmark_offset(s, i);
                let comp = landmark_complement(s, i);
                assert_eq!(off + comp, s);
                assert!(off <= d + 1 || comp <= d + 1);
                assert_eq!(landmark_offset(s, i + s), off);
                assert_ne!(landmark_index(s, i + s), landmark_index(s, i));
                for j in 0..15i64 {
                    let same_pair = landmark_index(s, i) == landmark_index(s, j)
                        && landmark_offset(s, i) == landmark_offset(s, j);
                    assert_eq!(same_pair, i == j);
                }
            }
        }
    }

    // 2. With one tag value for every vertex, all interior positions of a path of length
    // n >= 2d + 3 have the same radius-d profile; d+1 and d+2 are two such positions.
    for d in 0..4i64 {
        for n in (2 * d + 3)..(2 * d + 8) {
            for i in (d + 1)..(n - d) {
                assert_eq!(uniform_mutated_radius_d_profile(n, d, i), (false, false, true));
            }
            assert!(d + 2 < n - d);
            assert_eq!(uniform_mutated_radius_d_profile(n, d, d + 1), uniform_mutated_radius_d_profile(n, d, d + 2));
        }
    }

    // 3. 32 histories, target = bit count mod 3: the encoding fits in 4 memory values
    // and identifies two histories exactly when the target does.
    let target_quot = |h: i64| i64::from(h.count_ones()) % 3;
    let (q_card, m_card) = (3i64, 4i64);
    for h in 0..32i64 {
        assert!(target_quot(h) < q_card);
        assert!(encode_quot(&target_quot, h) < m_card);
        for h2 in 0..32i64 {
            assert_eq!(encode_quot(&target_quot, h) == encode_quot(&target_quot, h2), target_quot(h) == target_quot(h2));
        }
    }

    // 4. A w-bit window of a k-bit history, w < k: fewer window values than histories,
    // the encoding ignores bits from position w upward.
    for k in 2..6u32 {
        for w in 1..k {
            let m_win = 1i64 << w;
            assert!(m_win < (1i64 << k));
            assert!((1i64 << k) - m_win >= 1);
            for h in 0..(1i64 << k) {
                assert!(sliding_window_encode(w, h) < m_win);
                assert_eq!(sliding_window_encode(w, h + (1i64 << w)), sliding_window_encode(w, h));
                for h2 in 0..(1i64 << k) {
                    assert_eq!(
                        sliding_window_encode(w, h) == sliding_window_encode(w, h2),
                        (h % (1i64 << w)) == (h2 % (1i64 << w))
                    );
                }
            }
        }
    }

    // 5. OWE-08: among the 16 lifts of the base flip, exactly the sheet flip and its
    // dual have no 2-step fixed point; every lift has the base projection of the
    // trivial step for horizons 0..=6.
    let mut irrefl_bits = Vec::new();
    for bits in product(&BOOLS, 4) {
        let (f_ff, f_ft, f_tf, f_tt) = (bits[0], bits[1], bits[2], bits[3]);
        let step_fn = move |p: P2| lift_from_bits(f_ff, f_ft, f_tf, f_tt, p);
        let irrefl = is_two_step_irrefl(&step_fn);
        let char_cond = (f_ft == !f_ff) && (f_tf == !f_ff) && (f_tt == f_ff);
        assert_eq!(irrefl, char_cond);
        if irrefl {
            irrefl_bits.push((f_ff, f_ft, f_tf, f_tt));
        }
        for n_hor in 0..7usize {
            for p0 in STATES_2X2 {
                assert_eq!(iter_step(&step_fn, n_hor, p0).0, iter_step(&step4_triv, n_hor, p0).0);
                assert_eq!(iter_step(&step4_sheet, n_hor, p0).0, iter_step(&step4_triv, n_hor, p0).0);
            }
        }
    }
    assert_eq!(irrefl_bits, vec![(false, true, true, false), (true, false, false, true)]);
    for p0 in STATES_2X2 {
        assert_eq!(lift_from_bits(false, true, true, false, p0), step4_sheet(p0));
        assert_eq!(lift_from_bits(true, false, false, true, p0), step4_sheet_dual(p0));
    }
    // Among k, s in 3..=5 and a in 1..=3, k*s + a <= 10 only at (3, 3, 1).
    // (Python also asserted the literal (3 - 1) + 3 + 1 == 6; not ported.)
    for k_p in 3..6i64 {
        for s_p in 3..6i64 {
            for a_p in 1..4i64 {
                assert_eq!(k_p * s_p + a_p <= 10, k_p == 3 && s_p == 3 && a_p == 1);
            }
        }
    }

    // 6. OWE-09: integer checks on the two calibration sums (positivity cone, equal
    // weights, the collinear family) and two cost comparisons.
    for c1 in -4..7i64 {
        for c2 in -4..10i64 {
            let w1 = c2 - c1;
            let w2 = 2 * c1 - c2;
            assert_eq!(w1 > 0 && w2 > 0, c1 < c2 && c2 < 2 * c1);
            for w0 in 1..4i64 {
                assert_eq!(w1 == w0 && w2 == w0, c1 == 2 * w0 && c2 == 3 * w0);
            }
        }
    }
    for (w1_c, w2_c) in [(2i64, 3i64), (4, 1)] {
        let c1_col = w1_c + 2 * w2_c;
        let c2_col = 2 * w1_c + 4 * w2_c;
        assert_eq!(c2_col, 2 * c1_col);
        for t_shift in -2..3i64 {
            let (w1_s, w2_s) = (w1_c + 2 * t_shift, w2_c - t_shift);
            assert_eq!(w1_s + 2 * w2_s, c1_col);
            assert_eq!(2 * w1_s + 4 * w2_s, 2 * c1_col);
            assert_eq!(w1_s - w2_s, (w1_c - w2_c) + 3 * t_shift);
        }
    }
    assert!(two_orbit_triangle_cost(1, 2, 1, 0, 0) < two_orbit_triangle_cost(1, 2, 0, 1, 0));
    assert!(two_orbit_triangle_cost(2, 1, 0, 1, 0) < two_orbit_triangle_cost(2, 1, 1, 0, 0));

    // 7. The recorded receipt for the Lean module says: verified, 38 theorems, axioms
    // within {propext, Quot.sound}. This reads the receipt file; it does not run Lean.
    let rec = read_json("dag/derivations/06_wdp/lean_receipts/wdp_bridge_obligation_reductions_verification.json").expect("receipt");
    assert_eq!(rec["verified"], true);
    assert_eq!(rec["theorems_checked"], 38);
    let allowed = rec["allowed_axioms"].as_array().expect("allowed_axioms");
    assert!(allowed.iter().all(|a| ALLOWED_S0_AXIOMS.contains(&a.as_str().expect("axiom name"))));
}

#[test]
fn test_owe07_owe05_and_owe06_constructive_reductions_and_obstructions() {
    // 1. OWE-07: appending the length as a new entry yields a pair of distinct indices;
    // a single deduplicated token yields a pair of equal entries; the identity step
    // never leaves its start.
    for n_len in 1..7i64 {
        let data: Vec<i64> = (0..n_len).collect();
        let (new_data, (u_idx, v_idx)) = untagged_refl_step(&data);
        assert_eq!(new_data.len() as i64, n_len + 1);
        assert!(u_idx < n_len);
        assert_eq!(v_idx, n_len);
        assert_ne!(u_idx, v_idx);
    }
    for t_tok in 0..5i64 {
        let (_, (d_u, d_v)) = dedup_single_step(t_tok);
        assert_eq!(d_u, d_v);
    }
    for k_hor in 0..6usize {
        assert_eq!(iter_step(&|n: i64| n, k_hor, 1), 1);
    }

    // 2. OWE-07: the 3-cycle shows a new observation at steps 1 and 2 and none at step
    // 3; the Bool involution shows none at step 2.
    let obs_id = |x: &i64| *x;
    assert!(acquires_fresh_at(&step_fin3, &obs_id, 0, 0));
    assert!(acquires_fresh_at(&step_fin3, &obs_id, 0, 1));
    assert_eq!(iter_step(&step_fin3, 3, 0), 0);
    assert!(!acquires_fresh_at(&step_fin3, &obs_id, 0, 2));
    assert!(!acquires_fresh_at(&|b: bool| !b, &|b: &bool| *b, false, 1));

    // 3. OWE-07: a guarded run reaches its target with exactly enough fuel and then
    // stops; an all-idle external schedule does not move.
    for s_init in 0..4i64 {
        for k_steps in 0..6usize {
            let target = s_init + k_steps as i64;
            let guard_fn = |x: i64| below_target_guard(target, x);
            let inc = |x: i64| x + 1;
            let reached = endogenous_run(&guard_fn, &inc, k_steps, s_init);
            assert_eq!(reached, target);
            assert!(!guard_fn(reached));
            assert_eq!(endogenous_run(&guard_fn, &inc, 5, reached), reached);
            assert_eq!(external_sched_run(&inc, &vec![false; k_steps], s_init), s_init);
        }
    }

    // 4. OWE-05: of the 16 relations on Bool, three are irreflexive and inhabited; one
    // of them is the forward cut alone, one is the symmetric pair. Restricted to the
    // diagonal, an irreflexive relation on Bool is false.
    // (Python also asserted `not ((not r) and r)` for both r, and a block "4b" whose
    // assertions compared an expression with itself; neither is ported.)
    let mut irrefl_inhabited = Vec::new();
    for bits in product(&BOOLS, 4) {
        let (r_ff, r_ft, r_tf, r_tt) = (bits[0], bits[1], bits[2], bits[3]);
        let rel = move |x: bool, y: bool| rel2_from_bits(r_ff, r_ft, r_tf, r_tt, x, y);
        let both = is_irrefl2(&rel) && is_inhabited2(&rel);
        let expected = !r_ff && !r_tt && (r_ft || r_tf);
        assert_eq!(both, expected);
        if both {
            irrefl_inhabited.push((r_ff, r_ft, r_tf, r_tt));
        }
        assert_eq!(both && !r_tf, !r_ff && r_ft && !r_tf && !r_tt);
        assert_eq!(both && (r_ft == r_tf), !r_ff && r_ft && r_tf && !r_tt);
        for f_unit_val in BOOLS {
            assert!(!rel2_from_bits(false, r_ft, r_tf, false, f_unit_val, f_unit_val));
        }
    }
    assert_eq!(
        irrefl_inhabited,
        vec![(false, false, true, false), (false, true, false, false), (false, true, true, false)]
    );

    // 5. OWE-06: no map Bool -> Fin 3 is onto; exactly two maps Bool x Bool -> Fin 3
    // send the diagonal to 0 and the two off-diagonal pairs to distinct nonzero values;
    // a map that is symmetric and constant on the diagonal is not onto.
    let fin3: BTreeSet<i64> = [0, 1, 2].into_iter().collect();
    for v_false in 0..3i64 {
        for v_true in 0..3i64 {
            let image: BTreeSet<i64> = [v_false, v_true].into_iter().collect();
            assert_ne!(image, fin3);
        }
    }
    let mut valid_quots = Vec::new();
    for vals in product(&[0i64, 1, 2], 4) {
        let (v_ff, v_ft, v_tf, v_tt) = (vals[0], vals[1], vals[2], vals[3]);
        if v_ff == 0 && v_tt == 0 && v_ft != 0 && v_tf != 0 && v_ft != v_tf {
            valid_quots.push((v_ff, v_ft, v_tf, v_tt));
        }
        if v_ff == v_tt && v_ft == v_tf {
            let image: BTreeSet<i64> = vals.iter().copied().collect();
            assert_ne!(image, fin3);
        }
    }
    assert_eq!(valid_quots, vec![(0, 1, 2, 0), (0, 2, 1, 0)]);

    // 6. OWE-06: signs in -2..=2 for which the triangle combination vanishes on the two
    // vertex indicators are those with s01 == s12 and s02 == -s01; the signs (1, 1, -1)
    // and (-1, -1, 1) vanish on all values in -2..=2, the unsigned (1, 1, 1) does not.
    for s01 in -2..3i64 {
        for s12 in -2..3i64 {
            for s02 in -2..3i64 {
                let exact_elem = tri_comp(s01, s12, s02, 0, 1, 0) == 0 && tri_comp(s01, s12, s02, 0, 0, 1) == 0;
                assert_eq!(exact_elem, s01 == s12 && s02 == -s01);
                assert_eq!(exact_elem && s01 == 1, s01 == 1 && s12 == 1 && s02 == -1);
            }
        }
    }
    for v0 in -2..3i64 {
        for v1 in -2..3i64 {
            for v2 in -2..3i64 {
                assert_eq!(tri_comp(1, 1, -1, v0, v1, v2), 0);
                assert_eq!(tri_comp(-1, -1, 1, v0, v1, v2), 0);
                assert_eq!(tri_comp(1, 1, 1, v0, v1, v2), 2 * (v2 - v0));
            }
        }
    }
    assert_eq!(tri_comp(1, 1, 1, 0, 0, 1), 2);

    // 7. OWE-10: the fibre of a residue a mod n inside 0..2n is {a, a + n}, one element
    // in each half.
    for n_mod in 1..6i64 {
        for a_res in 0..n_mod {
            for b_fine in 0..(2 * n_mod) {
                let in_fiber = b_fine % n_mod == a_res;
                assert_eq!(in_fiber, b_fine == a_res || b_fine == a_res + n_mod);
                assert_eq!(in_fiber && b_fine < n_mod, b_fine == a_res);
                assert_eq!(in_fiber && b_fine >= n_mod, b_fine == a_res + n_mod);
            }
            assert_ne!(a_res, a_res + n_mod);
            assert_eq!(a_res % n_mod, (a_res + n_mod) % n_mod);
        }
    }

    // 8. OWE-10: reduction mod n factors through reduction mod 2n and ignores shifts by
    // multiples of n; a and a + n differ mod 2n.
    for n_mod in 1..6i64 {
        for x_val in 0..(4 * n_mod) {
            assert_eq!((x_val % (2 * n_mod)) % n_mod, x_val % n_mod);
            for k_shift in 0..5i64 {
                assert_eq!((x_val + k_shift * n_mod) % n_mod, x_val % n_mod);
            }
        }
        for a_res in 0..n_mod {
            assert_ne!(a_res % (2 * n_mod), (a_res + n_mod) % (2 * n_mod));
        }
    }

    // 9. OWE-10: simplices up to dimension d fit in v vertices iff d + 1 <= v. Bool has
    // no pairwise-distinct triple; Fin 3 has one and has no pairwise-distinct 4-tuple.
    for d_dim in 0..6i64 {
        assert_eq!(simplex_min_vertices(d_dim), d_dim + 1);
        for v_card in 0..8i64 {
            let all_le = (0..=d_dim).all(|k| simplex_min_vertices(k) <= v_card);
            assert_eq!(all_le, d_dim + 1 <= v_card);
        }
    }
    let pairwise_distinct = |v: &[i64]| v.iter().copied().collect::<BTreeSet<i64>>().len() == v.len();
    assert!(!product(&[0i64, 1], 3).iter().any(|t| pairwise_distinct(t)));
    // Python: `len({0, 1, 2}) == 3` on a literal; here the triple is searched for.
    assert!(product(&[0i64, 1, 2], 3).iter().any(|t| pairwise_distinct(t)));
    assert!(!product(&[0i64, 1, 2], 4).iter().any(|t| pairwise_distinct(t)));
}

// ---- Cross-node integration seams ----

/// DER-45 cut -> DER-32 typed history -> DER-34 relation -> DER-39 bounded equivalence,
/// on one 4-state system whose report uses the two endpoints of the forward cut.
#[test]
fn test_layer1_cut_to_layer3_genesis_to_finite_distinction_and_behavioral_quotient() {
    let cut = forward_cut_bool();
    assert!(cut.is_valid());
    assert_ne!(cut.first, cut.second);

    // Event 0 walks the chain 0 -> 1 -> 2 -> 3 (3 is absorbing); event 1 is accepted as
    // a no-op at the even states 0 and 2 and refused at the odd states.
    let step_table: BTreeMap<(i64, i64), i64> =
        [((0, 0), 1), ((1, 0), 2), ((2, 0), 3), ((3, 0), 3), ((0, 1), 0), ((2, 1), 2)].into_iter().collect();
    let step_fn = |s: &i64, e: &i64| step_table.get(&(*s, *e)).copied();
    let (lo, hi) = (cut.first, cut.second);
    let report_fn = move |s: i64| if s == 3 { hi } else { lo };

    let hist_reached = construct_typed_history_from_replay(&step_fn, &[0i64, 0], 0).expect("accepted trace");
    assert_eq!(hist_reached.dst, 2);
    assert!(construct_typed_history_from_replay(&step_fn, &[0i64, 1], 0).is_none());

    // With refusals totalized to no-ops, both the horizon-3 relation and the depth-3
    // bounded equivalence are equality on the 4 states.
    let total_upd = |s: i64, e: i64| step_table.get(&(s, e)).copied().unwrap_or(s);
    let total_act = |e: &i64, s: i64| step_table.get(&(s, *e)).copied().unwrap_or(s);
    for x in 0..4i64 {
        for y in 0..4i64 {
            let fd_eq = wd2_related(&report_fn, &total_upd, &[0, 1], 3, x, y);
            let bq_eq = bq_bounded_eq(&total_act, &report_fn, &[0i64, 1], 3, x, y);
            assert_eq!(fd_eq, x == y);
            assert_eq!(bq_eq, x == y);
        }
    }
}

/// DER-36 packet with a DER-42 cochain total as readout, then one DER-52 decode.
#[test]
fn test_layer3_retention_to_layer4_cochain_and_local_compatibility_seam() {
    fn phi(e: &&'static str) -> i64 {
        match *e {
            "e01" => 3,
            "e12" => 5,
            "e02" => 8,
            other => panic!("unknown edge {other}"),
        }
    }
    let pkt: RetentionPacket<&'static str, Vec<&'static str>, i64> = assemble_packet(
        |e: &&'static str, w: &Vec<&'static str>| {
            let mut out = w.clone();
            out.push(*e);
            out
        },
        |w: &Vec<&'static str>| cochain_total(&phi, w),
        |a: &i64, b: &i64| a == b,
    );
    // The two sides of the face have equal totals and stay related to depth 2 under all
    // three edge inputs.
    let w_side = vec!["e01", "e12"];
    let w_direct = vec!["e02"];
    assert_eq!((pkt.readout)(&w_side), 8);
    assert_eq!((pkt.readout)(&w_direct), 8);
    assert!(forward_approximation_packet(&pkt, &["e01", "e12", "e02"], 2, &w_side, &w_direct));

    let present_bits = (true, false, true);
    let decoded_bits = binary_decoder_3bit(complete_observer_3bit(present_bits));
    assert!(repair_class_3bit(present_bits, decoded_bits));
}

// ---- Mutation and negative controls ----

/// Four deliberately wrong operators, each written out as a closure next to the correct
/// one, and each shown to fail an invariant that the correct one passes. Python stated
/// mutants 1, 3 and 4 partly in comments; here each mutant is executed.
#[test]
fn test_mutated_operators_fail_invariants() {
    // 1. DER-31: a relation that also identifies 0 and 1 is not compatible with the
    // step, because step(0) and step(1) are observed differently.
    let step = |_e: i64, s: i64| (s + 1).min(2);
    let obs = |s: i64| i64::from(s == 2);
    let good_equiv = |x: i64, y: i64| x == y;
    let bad_equiv = |x: i64, y: i64| ((x == 0 || x == 1) && (y == 0 || y == 1)) || x == y;
    assert!(bad_equiv(0, 1));
    assert_ne!(obs(step(0, 0)), obs(step(0, 1)));
    let respects_step = |rel: &dyn Fn(i64, i64) -> bool| {
        (0..3i64).all(|x| (0..3i64).all(|y| !rel(x, y) || obs(step(0, x)) == obs(step(0, y))))
    };
    assert!(respects_step(&good_equiv));
    assert!(!respects_step(&bad_equiv));

    // 2. DER-35: the identity rank strictly descends along a chain and does not along
    // the 3-cycle obtained by adding one back edge.
    let chain_rel = |x: i64, y: i64| [(1, 0), (2, 1)].contains(&(x, y));
    let cyclic_rel = |x: i64, y: i64| [(0, 1), (1, 2), (2, 0)].contains(&(x, y));
    let rank = |x: i64| x;
    let descends = |rel: &dyn Fn(i64, i64) -> bool| {
        (0..3i64).all(|x| (0..3i64).all(|y| !rel(x, y) || rank(y) < rank(x)))
    };
    assert!(descends(&chain_rel));
    assert!(!descends(&cyclic_rel));

    // 3. DER-37: after identify(0, 1) the S assertion that sat at (0, 2) sits at (0, 1).
    // The correct remove at the shifted index is accepted; a remove that keeps the old
    // index is refused.
    let init = Source25State {
        n: 3,
        r_mat: vec![vec![0, 1, 0], vec![0, 0, 1], vec![0, 0, 0]],
        s_mat: vec![vec![0, 0, 1], vec![0, 0, 0], vec![0, 0, 0]],
        filled: vec![],
    };
    let stepped = source25_step_with(matrix_push, &init, &Change::Identify(0, 1)).expect("identify accepted");
    assert_eq!(stepped.s_mat[0][1], 1);
    assert_eq!(stepped.s(0, 2), 0);
    let shifted_remove = Change::Remove(Rel25::S, 0, 1);
    let unshifted_remove = Change::Remove(Rel25::S, 0, 2);
    let after = source25_step_with(matrix_push, &stepped, &shifted_remove).expect("shifted remove accepted");
    assert_eq!(after.s(0, 1), 0);
    assert!(source25_step_with(matrix_push, &stepped, &unshifted_remove).is_none());

    // 4. DER-56: an end-to-end test that counts ControlOnly as discharged disagrees with
    // the status-vector equivalence on a vector containing ControlOnly; a landmark key
    // without the index collides on positions one period apart.
    let d = Status::Discharged;
    let vec_ctrl = [d, Status::ControlOnly, d, d, d];
    assert!(controls_run_5(&vec_ctrl));
    assert!(!end_to_end_5(&vec_ctrl));
    let no_ctrl_only = |v: &[Status]| v.iter().all(|&s| s != Status::ControlOnly);
    let mutant_end_to_end = |v: &[Status]| v.iter().all(|&s| s != Status::Open);
    assert_eq!(end_to_end_5(&vec_ctrl), controls_run_5(&vec_ctrl) && no_ctrl_only(&vec_ctrl));
    assert_ne!(mutant_end_to_end(&vec_ctrl), controls_run_5(&vec_ctrl) && no_ctrl_only(&vec_ctrl));

    let full_key = |s: i64, i: i64| (landmark_index(s, i), landmark_offset(s, i));
    let anonymous_key = |s: i64, i: i64| landmark_offset(s, i);
    assert_eq!(landmark_offset(4, 3), landmark_offset(4, 7));
    assert_ne!(landmark_index(4, 3), landmark_index(4, 7));
    assert_ne!(full_key(4, 3), full_key(4, 7));
    assert_eq!(anonymous_key(4, 3), anonymous_key(4, 7));
}

// ---- Claim hygiene ----

const THIS_FILE: &str = "code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs";

/// The terms to keep out of this file, assembled from halves so that the list itself
/// does not contain them.
fn banned_terms() -> Vec<&'static str> {
    vec![
        concat!("meta", "physics"),
        concat!("onto", "logy"),
        concat!("philo", "sophy"),
        concat!("philo", "sophical"),
        concat!("pro", "ves"),
        concat!("pro", "ve"),
        concat!("pro", "ved"),
        concat!("pro", "ving"),
        concat!("guaran", "tees"),
        concat!("mathemati", "cally verifies"),
        concat!("fundamen", "tally"),
        concat!("true intelli", "gence"),
        concat!("impos", "sible"),
        concat!("univer", "sal"),
        concat!("flaw", "less"),
        concat!("perfe", "ctly"),
        concat!("clear", "ly"),
        concat!("obviou", "sly"),
        concat!("simp", "ly"),
        concat!("mere", "ly"),
        concat!("weapon", "ized"),
    ]
}

/// Case-insensitive whole-word occurrences of the banned terms, with the same word
/// boundary as the Python regex `\b(...)\b` (word characters: alphanumerics and `_`).
fn banned_matches(text: &str) -> Vec<String> {
    let lower = text.to_lowercase();
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut found = Vec::new();
    for term in banned_terms() {
        let mut from = 0;
        while let Some(pos) = lower[from..].find(term) {
            let start = from + pos;
            let end = start + term.len();
            let before_ok = lower[..start].chars().next_back().map_or(true, |c| !is_word(c));
            let after_ok = lower[end..].chars().next().map_or(true, |c| !is_word(c));
            if before_ok && after_ok {
                found.push(term.to_string());
            }
            from = start + lower[start..].chars().next().map_or(1, char::len_utf8);
        }
    }
    found
}

/// Scans this Rust source file (every line; Python skipped the two lines that defined
/// its own list) for the banned terms. A positive control first shows that the scanner
/// reports a planted term and ignores the same letters inside a longer word.
#[test]
fn test_claim_hygiene_clean() {
    let planted = format!("It {} holds; {}ment is fine.", banned_terms()[18].to_uppercase(), "im".to_string() + banned_terms()[5]);
    assert_eq!(banned_matches(&planted), vec![banned_terms()[18].to_string()]);

    let path = repo_path(THIS_FILE);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert!(text.contains("fn test_claim_hygiene_clean"), "scanned the wrong file: {}", path.display());
    let matches = banned_matches(&text);
    assert!(matches.is_empty(), "Forbidden Claim Hygiene terms found: {matches:?}");
}
