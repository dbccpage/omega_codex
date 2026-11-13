//! Finite model checks for the WDP layer-6 and transport-batch nodes.
//!
//! Rust port of `tests/test_wdp_layer6_suites.py`. Section 1 holds small exact domain
//! models (integers, booleans, finite maps, exact rationals; no floats), section 2 holds
//! one `#[test]` per Python test method with the same name, section 3 holds hand-written
//! operator mutants with their oracles, and the last test scans this file for a list of
//! overclaiming words.
//!
//! What these tests are: each one evaluates a small finite model on the listed instances
//! and asserts the outcome. The DER-nn / OWE-nn labels name the node whose statement the
//! model mirrors; nothing here checks a Lean theorem or reads a receipt.
//!
//! Differences from the Python file (each one deliberate):
//! - `random.Random(seed)` cannot be reproduced bit for bit. `SplitMix64` below is used
//!   with the same seeds (42, 1337, 2026), the same sample counts and the same inclusive
//!   ranges; the sampled values differ from the Python run.
//! - Python `Any`-typed models get concrete or generic Rust types; tagged strings are
//!   enums, so the "unknown tag" error branches of `paf_arity_cost` cannot be reached and
//!   are not ported.
//! - Model functions that no Python test calls are not ported: `oct_d2`,
//!   `Alternative.unit`, `Alternative.eval`, `Signed.eval`, `Cochain4.sector_even`,
//!   `Cochain4.sector_odd`, `fd_run_word`, `bor_status_rank`, and the `terminal` field
//!   plus the five pass-through entries of `OriginalObserverModel.adapt_original`.
//! - Assertions that compare a literal with a literal are dropped or replaced by a
//!   computed version. Each such place carries a "Python:" note.
//! - Section 3: Python flips an operator through the `ast` module. Here every mutant is a
//!   hand-written copy with the same operator flipped at the place the Python transformer
//!   reaches first. The transformers call `generic_visit` before testing a node, so
//!   "first" means first in post-order: in a left-nested chain `a - b + c` the innermost
//!   left operator is reached before the outer one. Each mutant says which operator that is.
//! - OWE-12: `tests/test_owe12_cost_replay.py` is ported in the sibling crate
//!   `checks_g03` (module `owe12`), which this crate does not depend on. The two tests
//!   that need it (`test_seam5_bridge_reductions_to_owe12_positive_cost_replay` and
//!   `test_ast_mutations_owe12_positive_cost_replay_bridge_killed`) are behind
//!   `#[cfg(feature = "owe12")]`. To enable them the lead must add
//!   `checks_g03 = { path = "../checks_g03" }` to this crate's dependencies and build
//!   with `--features owe12`. They were compiled and run against checks_g03 from a
//!   scratch manifest (both pass); the default build of this crate does not build them.
//! - The hygiene test scans this Rust file (all of it) in place of the Python file.

use checks_g02::trotter::{self, Q};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;

// ============================================================================
// SECTION 0: helpers
// ============================================================================

/// SplitMix64, a small deterministic generator. Stand-in for `random.Random(seed)`:
/// same seeds, counts and ranges as the Python tests, different values.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        SplitMix64(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// An integer in the inclusive range `lo..=hi` (reduction by remainder; the bias is
    /// irrelevant for these spans of at most 101 values).
    fn randint(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    fn randints<const N: usize>(&mut self, lo: i64, hi: i64) -> [i64; N] {
        let mut out = [0i64; N];
        for slot in out.iter_mut() {
            *slot = self.randint(lo, hi);
        }
        out
    }
}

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

fn binomial(n: i64, k: i64) -> i64 {
    (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
}

// ============================================================================
// SECTION 1: exact discrete domain models
// ============================================================================

// --- DER-53: cochains on K4 ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cochain0 {
    p0: i64,
    p1: i64,
    p2: i64,
    p3: i64,
}

impl Cochain0 {
    fn new(p0: i64, p1: i64, p2: i64, p3: i64) -> Self {
        Cochain0 { p0, p1, p2, p3 }
    }
    fn from_arr(a: [i64; 4]) -> Self {
        Cochain0::new(a[0], a[1], a[2], a[3])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cochain1 {
    e01: i64,
    e02: i64,
    e03: i64,
    e12: i64,
    e13: i64,
    e23: i64,
}

impl Cochain1 {
    fn from_arr(a: [i64; 6]) -> Self {
        Cochain1 { e01: a[0], e02: a[1], e03: a[2], e12: a[3], e13: a[4], e23: a[5] }
    }
    fn to_arr(self) -> [i64; 6] {
        [self.e01, self.e02, self.e03, self.e12, self.e13, self.e23]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cochain2 {
    f012: i64,
    f013: i64,
    f023: i64,
    f123: i64,
}

impl Cochain2 {
    const ZERO: Cochain2 = Cochain2 { f012: 0, f013: 0, f023: 0, f123: 0 };
    fn from_arr(a: [i64; 4]) -> Self {
        Cochain2 { f012: a[0], f013: a[1], f023: a[2], f123: a[3] }
    }
    fn to_arr(self) -> [i64; 4] {
        [self.f012, self.f013, self.f023, self.f123]
    }
}

fn k4_d0(phi: Cochain0) -> Cochain1 {
    Cochain1 {
        e01: phi.p1 - phi.p0,
        e02: phi.p2 - phi.p0,
        e03: phi.p3 - phi.p0,
        e12: phi.p2 - phi.p1,
        e13: phi.p3 - phi.p1,
        e23: phi.p3 - phi.p2,
    }
}

fn k4_add1(w: Cochain1, eta: Cochain1) -> Cochain1 {
    let (a, b) = (w.to_arr(), eta.to_arr());
    Cochain1::from_arr(std::array::from_fn(|i| a[i] + b[i]))
}

fn k4_smul1(c: i64, w: Cochain1) -> Cochain1 {
    Cochain1::from_arr(w.to_arr().map(|x| c * x))
}

fn k4_d1(w: Cochain1) -> Cochain2 {
    Cochain2 {
        f012: w.e01 + w.e12 - w.e02,
        f013: w.e01 + w.e13 - w.e03,
        f023: w.e02 + w.e23 - w.e03,
        f123: w.e12 + w.e23 - w.e13,
    }
}

fn k4_bianchi_cycle_sum(f: Cochain2) -> i64 {
    f.f012 - f.f013 + f.f023 - f.f123
}

fn regge_vertex_deficit(full_turn: i64, angle_sum: i64) -> i64 {
    full_turn - angle_sum
}

fn equilateral_vertex_deficit(sixth_turn: i64, k: i64) -> i64 {
    regge_vertex_deficit(6 * sixth_turn, k * sixth_turn)
}

fn discrete_minkowski_interval(c: i64, at: i64, ax: i64, nt: i64, nx: i64) -> i64 {
    (c * nt * at).pow(2) - (nx * ax).pow(2)
}

fn manhattan_steps(dx: i64, dy: i64) -> i64 {
    dx.abs() + dy.abs()
}

fn euclidean_sq_radius(dx: i64, dy: i64) -> i64 {
    dx * dx + dy * dy
}

// --- DER-54: window diagnostic ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Diag {
    Exact,
    ClosedResidual,
    ActiveClosureFailure,
}

fn classify_diag(phi: i64, gamma: i64) -> Diag {
    if phi == 0 {
        Diag::Exact
    } else if gamma == 0 {
        Diag::ClosedResidual
    } else {
        Diag::ActiveClosureFailure
    }
}

fn ratio_numerator(phi: i64, gamma: i64) -> Option<i64> {
    if phi > 0 {
        Some(gamma)
    } else {
        None
    }
}

fn tri_cost(x0: i64, x1: i64, x2: i64) -> i64 {
    (1 - (x1 - x0)).abs() + (1 - (x2 - x1)).abs() + (0 - (x2 - x0)).abs()
}

// --- DER-55: tetrahedron and pentachoron ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TetChain1 {
    e01: i64,
    e02: i64,
    e03: i64,
    e12: i64,
    e13: i64,
    e23: i64,
}

impl TetChain1 {
    const ZERO: TetChain1 = TetChain1 { e01: 0, e02: 0, e03: 0, e12: 0, e13: 0, e23: 0 };
    fn from_arr(a: [i64; 6]) -> Self {
        TetChain1 { e01: a[0], e02: a[1], e03: a[2], e12: a[3], e13: a[4], e23: a[5] }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TetChain2 {
    f0: i64,
    f1: i64,
    f2: i64,
    f3: i64,
}

impl TetChain2 {
    fn new(f0: i64, f1: i64, f2: i64, f3: i64) -> Self {
        TetChain2 { f0, f1, f2, f3 }
    }
    fn sub(self, o: TetChain2) -> TetChain2 {
        TetChain2::new(self.f0 - o.f0, self.f1 - o.f1, self.f2 - o.f2, self.f3 - o.f3)
    }
}

fn tet_d2(c: TetChain2) -> TetChain1 {
    TetChain1 {
        e01: c.f2 + c.f3,
        e02: c.f1 - c.f3,
        e03: -c.f1 - c.f2,
        e12: c.f0 + c.f3,
        e13: -c.f0 + c.f2,
        e23: c.f0 + c.f1,
    }
}

fn tet_d3(t0: i64) -> TetChain2 {
    TetChain2::new(t0, -t0, t0, -t0)
}

fn tet_coboundary_d1(w: TetChain1) -> TetChain2 {
    TetChain2 {
        f0: w.e01 + w.e12 - w.e02,
        f1: w.e01 + w.e13 - w.e03,
        f2: w.e02 + w.e23 - w.e03,
        f3: w.e12 + w.e23 - w.e13,
    }
}

fn tet_bianchi_charge(f: TetChain2) -> i64 {
    f.f0 - f.f1 + f.f2 - f.f3
}

fn prim_hollow_tet2(f: TetChain2) -> TetChain1 {
    TetChain1 { e01: 0, e02: -f.f0, e03: -f.f0 - f.f2, e12: 0, e13: f.f1 - f.f0 - f.f2, e23: 0 }
}

fn tet_l1_norm2(f: TetChain2) -> i64 {
    f.f0.abs() + f.f1.abs() + f.f2.abs() + f.f3.abs()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PentCochain2 {
    f012: i64,
    f013: i64,
    f014: i64,
    f023: i64,
    f024: i64,
    f034: i64,
    f123: i64,
    f124: i64,
    f134: i64,
    f234: i64,
}

impl PentCochain2 {
    fn from_arr(a: [i64; 10]) -> Self {
        PentCochain2 {
            f012: a[0],
            f013: a[1],
            f014: a[2],
            f023: a[3],
            f024: a[4],
            f034: a[5],
            f123: a[6],
            f124: a[7],
            f134: a[8],
            f234: a[9],
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PentCochain3 {
    t0123: i64,
    t0124: i64,
    t0134: i64,
    t0234: i64,
    t1234: i64,
}

fn pent_d2(f: PentCochain2) -> PentCochain3 {
    PentCochain3 {
        t0123: f.f123 - f.f023 + f.f013 - f.f012,
        t0124: f.f124 - f.f024 + f.f014 - f.f012,
        t0134: f.f134 - f.f034 + f.f014 - f.f013,
        t0234: f.f234 - f.f034 + f.f024 - f.f023,
        t1234: f.f234 - f.f134 + f.f124 - f.f123,
    }
}

fn pent_d3(g: PentCochain3) -> i64 {
    g.t1234 - g.t0234 + g.t0134 - g.t0124 + g.t0123
}

fn prim_pentachoron3(g: PentCochain3) -> PentCochain2 {
    PentCochain2::from_arr([0, 0, 0, 0, 0, 0, g.t0123, g.t0124, g.t0134, g.t0234])
}

fn cayley_step(w: i64) -> [[i64; 2]; 2] {
    [[1 - w * w, -2 * w], [2 * w, 1 - w * w]]
}

// --- DER-57: guarded schedule ---
/// `event == true` is a finish (supply returns), `false` is a start (supply is spent).
fn count_step(supply: i64, event: bool) -> Option<i64> {
    if event {
        Some(supply + 1)
    } else if supply > 0 {
        Some(supply - 1)
    } else {
        None
    }
}

fn run_guarded_schedule(supply: i64, word: &[bool]) -> Option<i64> {
    let mut curr = supply;
    for &ev in word {
        curr = count_step(curr, ev)?;
    }
    Some(curr)
}

fn is_prefix_safe(supply: i64, word: &[bool]) -> bool {
    let mut curr = supply;
    for &ev in word {
        if ev {
            curr += 1;
        } else {
            if curr <= 0 {
                return false;
            }
            curr -= 1;
        }
    }
    true
}

fn early_finish(word: &[bool]) -> bool {
    word.iter().enumerate().any(|(idx, &ev)| ev && word[idx + 1..].iter().any(|&later| !later))
}

// --- DER-60: free commutative monoid and its group completion ---
/// Finite multiset over generators: only positive counts are stored.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Alternative<G: Ord> {
    counts: BTreeMap<G, i64>,
}

impl<G: Ord + Clone> Alternative<G> {
    fn from_generators(items: &[G]) -> Self {
        let mut counts = BTreeMap::new();
        for g in items {
            *counts.entry(g.clone()).or_insert(0) += 1;
        }
        Alternative { counts }
    }

    fn zero() -> Self {
        Alternative { counts: BTreeMap::new() }
    }

    fn add(&self, other: &Self) -> Self {
        let mut counts = self.counts.clone();
        for (g, c) in &other.counts {
            *counts.entry(g.clone()).or_insert(0) += c;
        }
        counts.retain(|_, c| *c > 0);
        Alternative { counts }
    }
}

/// Finite signed multiset over generators: only non-zero net counts are stored.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Signed<G: Ord> {
    net_counts: BTreeMap<G, i64>,
}

impl<G: Ord + Clone> Signed<G> {
    /// Sum the given (generator, coefficient) pairs and keep the non-zero totals.
    fn from_pairs(pairs: impl IntoIterator<Item = (G, i64)>) -> Self {
        let mut net_counts = BTreeMap::new();
        for (g, c) in pairs {
            *net_counts.entry(g).or_insert(0) += c;
        }
        net_counts.retain(|_, c| *c != 0);
        Signed { net_counts }
    }

    fn from_difference(pos: &Alternative<G>, neg: &Alternative<G>) -> Self {
        let p = pos.counts.iter().map(|(g, c)| (g.clone(), *c));
        let n = neg.counts.iter().map(|(g, c)| (g.clone(), -*c));
        Signed::from_pairs(p.chain(n))
    }

    fn zero() -> Self {
        Signed { net_counts: BTreeMap::new() }
    }

    fn unit(x: G) -> Self {
        Signed::from_pairs([(x, 1)])
    }

    fn pairs(&self) -> impl Iterator<Item = (G, i64)> + '_ {
        self.net_counts.iter().map(|(g, c)| (g.clone(), *c))
    }

    fn add(&self, other: &Self) -> Self {
        Signed::from_pairs(self.pairs().chain(other.pairs()))
    }

    fn neg(&self) -> Self {
        Signed::from_pairs(self.pairs().map(|(g, c)| (g, -c)))
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn to_canonical_difference(&self) -> (Alternative<G>, Alternative<G>) {
        let mut pos = Vec::new();
        let mut neg = Vec::new();
        for (g, c) in self.pairs() {
            let target = if c > 0 { &mut pos } else { &mut neg };
            for _ in 0..c.abs() {
                target.push(g.clone());
            }
        }
        (Alternative::from_generators(&pos), Alternative::from_generators(&neg))
    }
}

fn tensor_product<A: Ord + Clone, B: Ord + Clone>(a: &Signed<A>, b: &Signed<B>) -> Signed<(A, B)> {
    let mut pairs = Vec::new();
    for (gx, cx) in a.pairs() {
        for (gy, cy) in b.pairs() {
            pairs.push(((gx.clone(), gy), cx * cy));
        }
    }
    Signed::from_pairs(pairs)
}

fn extend_binary<A: Ord + Clone, B: Ord + Clone, C: Ord + Clone>(
    op: impl Fn(&A, &B) -> C,
    a: &Signed<A>,
    b: &Signed<B>,
) -> Signed<C> {
    Signed::from_pairs(tensor_product(a, b).pairs().map(|((gx, gy), coeff)| (op(&gx, &gy), coeff)))
}

// --- DER-61: generator involution and integer Gram pairing ---
fn signed_dagger<G: Ord + Clone>(generator_dagger: impl Fn(&G) -> G, s: &Signed<G>) -> Signed<G> {
    Signed::from_pairs(s.pairs().map(|(g, c)| (generator_dagger(&g), c)))
}

fn ivec2_dot(u: (i64, i64), v: (i64, i64)) -> i64 {
    u.0 * v.0 + u.1 * v.1
}

fn observe_signed<G: Ord + Clone>(observer_fn: impl Fn(&G) -> (i64, i64), s: &Signed<G>) -> (i64, i64) {
    let mut out = (0, 0);
    for (g, count) in s.pairs() {
        let obs = observer_fn(&g);
        out.0 += count * obs.0;
        out.1 += count * obs.1;
    }
    out
}

fn observer_pairing<G: Ord + Clone>(observer_fn: impl Fn(&G) -> (i64, i64), a: &Signed<G>, b: &Signed<G>) -> i64 {
    ivec2_dot(observe_signed(&observer_fn, a), observe_signed(&observer_fn, b))
}

// --- DER-47: rooted tree gauge normalization ---
type Table = BTreeMap<(i64, i64), i64>;

fn table_get(table: &Table, x: i64, y: i64) -> i64 {
    table.get(&(x, y)).copied().unwrap_or(0)
}

fn tree_potential(root: i64, table: &Table, x: i64) -> i64 {
    if x == root {
        0
    } else {
        table_get(table, x, root)
    }
}

/// Normal table built from an arbitrary potential function; `tree_normal_table` is the
/// instance with `tree_potential`. The split lets one test plug in a corrupted potential.
fn normal_table_with(potential: impl Fn(i64) -> i64, table: &Table, vertices: &[i64]) -> Table {
    let mut res = Table::new();
    for &x in vertices {
        for &y in vertices {
            res.insert((x, y), table_get(table, x, y) - potential(x) + potential(y));
        }
    }
    res
}

fn tree_normal_table(root: i64, table: &Table, vertices: &[i64]) -> Table {
    normal_table_with(|x| tree_potential(root, table, x), table, vertices)
}

fn tree_shift_table(table: &Table, g: &BTreeMap<i64, i64>, vertices: &[i64]) -> Table {
    let gv = |x: i64| g.get(&x).copied().unwrap_or(0);
    let mut res = Table::new();
    for &x in vertices {
        for &y in vertices {
            res.insert((x, y), table_get(table, x, y) + gv(x) - gv(y));
        }
    }
    res
}

// --- DER-48: sparse chain transport bounds ---
fn geometric_sum(d: i64, r: u32) -> i64 {
    (0..r).map(|j| d.pow(j)).sum()
}

fn facet_majorant(q: u32) -> i64 {
    i64::from(q) * 2i64.pow(q + 1)
}

fn branching_majorant(q: u32) -> i64 {
    1 + facet_majorant(q + 1) + facet_majorant(q)
}

fn rank_majorant(m: i64) -> i64 {
    m * (m - 1) / 2
}

fn coefficient_mass(coeffs: &[i64]) -> i64 {
    coeffs.iter().map(|c| c.abs()).sum()
}

fn nonzero_count(coeffs: &[i64]) -> i64 {
    coeffs.iter().filter(|c| **c != 0).count() as i64
}

// --- DER-50: 4-cycle cochains ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cochain4 {
    e0: i64,
    e1: i64,
    e2: i64,
    e3: i64,
}

impl Cochain4 {
    fn holonomy(self) -> i64 {
        self.e0 + self.e1 + self.e2 + self.e3
    }
    fn l1_unweighted(self) -> i64 {
        self.e0.abs() + self.e1.abs() + self.e2.abs() + self.e3.abs()
    }
    fn l1_weighted(self, m0: i64, m1: i64, m2: i64, m3: i64) -> i64 {
        m0 * self.e0.abs() + m1 * self.e1.abs() + m2 * self.e2.abs() + m3 * self.e3.abs()
    }
    fn gamma2_sumsq(self) -> i64 {
        self.e0.pow(2) + self.e1.pow(2) + self.e2.pow(2) + self.e3.pow(2)
    }
}

// --- DER-51: filled triangle ---
/// Values on the three edges of the triangle, in the order e01, e12, e02.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TriEdges {
    e01: i64,
    e12: i64,
    e02: i64,
}

impl TriEdges {
    fn to_arr(self) -> [i64; 3] {
        [self.e01, self.e12, self.e02]
    }
    fn dot(self, o: TriEdges) -> i64 {
        self.e01 * o.e01 + self.e12 * o.e12 + self.e02 * o.e02
    }
}

fn tri_d0_map(f0: i64, f1: i64, f2: i64) -> TriEdges {
    TriEdges { e01: f1 - f0, e12: f2 - f1, e02: f2 - f0 }
}

fn tri_d1_map(x: TriEdges) -> i64 {
    x.e01 + x.e12 - x.e02
}

// --- DER-62: Gaussian integers ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct GaussianInt {
    re: i64,
    im: i64,
}

impl GaussianInt {
    const fn new(re: i64, im: i64) -> Self {
        GaussianInt { re, im }
    }
    fn add(self, o: GaussianInt) -> GaussianInt {
        GaussianInt::new(self.re + o.re, self.im + o.im)
    }
    fn mul(self, o: GaussianInt) -> GaussianInt {
        GaussianInt::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    fn norm_sq(self) -> i64 {
        self.re.pow(2) + self.im.pow(2)
    }
    fn conj(self) -> GaussianInt {
        GaussianInt::new(self.re, -self.im)
    }
}

// --- DER-70: admission totals ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct AdmissionTotals {
    n: i64,
    r: i64,
    s: i64,
    l: i64,
}

impl AdmissionTotals {
    fn potential(self) -> i64 {
        self.n + self.r + self.s + 2 * self.l
    }
    fn mass(self) -> i64 {
        self.r + self.s + self.l
    }
}

// --- DER-31: partial replay and vertex boundary ---
fn ghc_replay<S, E>(step_fn: impl Fn(&S, &E) -> Option<S>, events: &[E], state: S) -> Option<S> {
    let mut curr = state;
    for ev in events {
        curr = step_fn(&curr, ev)?;
    }
    Some(curr)
}

fn ghc_vertex_boundary(edges: &[(i64, i64)], vertex: i64) -> i64 {
    edges.iter().map(|&(src, dst)| i64::from(vertex == dst) - i64::from(vertex == src)).sum()
}

// --- DER-32: literal root ---
const LITERAL_ROOT: &str = "<>";

/// Returns the event list with the root supply event put in front, the replay result of
/// that list, and the replay result of the plain list.
fn gc_literal_root_replay<S: Clone, E: Clone>(
    step_fn: impl Fn(&S, &E) -> Option<S>,
    supply_fn: impl Fn(&str) -> E,
    events: &[E],
    initial: S,
) -> (Vec<E>, Option<S>, Option<S>) {
    let mut rooted_events = vec![supply_fn(LITERAL_ROOT)];
    rooted_events.extend_from_slice(events);
    let res_rooted = ghc_replay(&step_fn, &rooted_events, initial.clone());
    let res_plain = ghc_replay(&step_fn, events, initial);
    (rooted_events, res_rooted, res_plain)
}

// --- DER-34: Moore-machine horizon relations ---
fn fd_related(
    observe: &dyn Fn(i64) -> i64,
    update: &dyn Fn(i64, i64) -> i64,
    alphabet: &[i64],
    n: u32,
    s: i64,
    t: i64,
) -> bool {
    if n == 0 {
        return observe(s) == observe(t);
    }
    observe(s) == observe(t)
        && alphabet.iter().all(|&sym| fd_related(observe, update, alphabet, n - 1, update(s, sym), update(t, sym)))
}

fn fd_sharp_update(size: i64, state: i64, symbol: i64) -> i64 {
    if symbol == 0 {
        (state + 1).min(size - 1)
    } else {
        state
    }
}

fn fd_sharp_observe(size: i64, state: i64) -> i64 {
    if size == 0 {
        return 0;
    }
    i64::from(state + 1 == size)
}

// --- DER-35: two-sided relational refinement ---
type Rel<T> = BTreeSet<(T, T)>;

fn rr_refinement_step<L, R: PartialEq>(
    step_rel: &dyn Fn(&L, i64, i64) -> bool,
    report: &dyn Fn(i64) -> R,
    rel: &Rel<i64>,
    states: &[i64],
    labels: &[L],
) -> Rel<i64> {
    let mut refined = Rel::new();
    for &x in states {
        for &y in states {
            if !rel.contains(&(x, y)) || report(x) != report(y) {
                continue;
            }
            let forth_ok = labels.iter().all(|lbl| {
                states.iter().filter(|&&x_next| step_rel(lbl, x, x_next)).all(|&x_next| {
                    states.iter().any(|&y_next| step_rel(lbl, y, y_next) && rel.contains(&(x_next, y_next)))
                })
            });
            let back_ok = labels.iter().all(|lbl| {
                states.iter().filter(|&&y_next| step_rel(lbl, y, y_next)).all(|&y_next| {
                    states.iter().any(|&x_next| step_rel(lbl, x, x_next) && rel.contains(&(x_next, y_next)))
                })
            });
            if forth_ok && back_ok {
                refined.insert((x, y));
            }
        }
    }
    refined
}

fn rr_approximation<L, R: PartialEq>(
    step_rel: &dyn Fn(&L, i64, i64) -> bool,
    report: &dyn Fn(i64) -> R,
    depth: usize,
    states: &[i64],
    labels: &[L],
) -> Rel<i64> {
    let mut rel = Rel::new();
    for &x in states {
        for &y in states {
            if report(x) == report(y) {
                rel.insert((x, y));
            }
        }
    }
    for _ in 0..depth {
        rel = rr_refinement_step(step_rel, report, &rel, states, labels);
    }
    rel
}

// --- DER-36: retention choices ---
fn rc_run<I, S>(update: impl Fn(&I, &S) -> S, word: &[I], x: S) -> S {
    let mut curr = x;
    for item in word {
        curr = update(item, &curr);
    }
    curr
}

fn rc_nontransitive_tolerance(r1: char, r2: char) -> bool {
    !((r1 == 'a' && r2 == 'c') || (r1 == 'c' && r2 == 'a'))
}

fn rc_word_compatible<I, S: Clone, R>(
    update: impl Fn(&I, &S) -> S,
    readout: impl Fn(&S) -> R,
    comparison: impl Fn(R, R) -> bool,
    words: &[Vec<I>],
    x: &S,
    y: &S,
) -> bool {
    words
        .iter()
        .all(|w| comparison(readout(&rc_run(&update, w, x.clone())), readout(&rc_run(&update, w, y.clone()))))
}

// --- DER-37: matrix push versus fiber push ---
fn s25_incidence(q: &dyn Fn(i64) -> i64, target: i64, source: i64) -> i64 {
    i64::from(q(source) == target)
}

fn s25_fiber_push(vertices: &[i64], q: &dyn Fn(i64) -> i64, table: &dyn Fn(i64, i64) -> i64, i: i64, j: i64) -> i64 {
    let mut total = 0;
    for &x in vertices {
        for &y in vertices {
            if q(x) == i && q(y) == j {
                total += table(x, y);
            }
        }
    }
    total
}

fn s25_matrix_push(vertices: &[i64], q: &dyn Fn(i64) -> i64, table: &dyn Fn(i64, i64) -> i64, i: i64, j: i64) -> i64 {
    let mut total = 0;
    for &y in vertices {
        let mut inner = 0;
        for &x in vertices {
            inner += s25_incidence(q, i, x) * table(x, y);
        }
        total += inner * s25_incidence(q, j, y);
    }
    total
}

fn s25_identification_map(x: i64, y: i64, vertex: i64) -> i64 {
    if vertex == y {
        return x;
    }
    vertex - i64::from(y < vertex)
}

// --- DER-38: repair by a coboundary ---
fn ct_repairs(
    add_fn: impl Fn(i64, i64) -> i64,
    d_fn: impl Fn(i64) -> i64,
    candidates: impl IntoIterator<Item = i64>,
    x: i64,
    y: i64,
) -> bool {
    candidates.into_iter().any(|r| y == add_fn(x, d_fn(r)))
}

// --- DER-39: bounded behavioral equality ---
fn bq_bounded_behavioral_eq<A: Clone, S: Clone, O: PartialEq>(
    action: impl Fn(&A, &S) -> S,
    observe: impl Fn(&S) -> O,
    alphabet: &[A],
    depth: usize,
    x: &S,
    y: &S,
) -> bool {
    for length in 0..=depth {
        for word in product(alphabet, length) {
            if observe(&rc_run(&action, &word, x.clone())) != observe(&rc_run(&action, &word, y.clone())) {
                return false;
            }
        }
    }
    true
}

// --- DER-40: congruence closure ---
/// Smallest relation found by the Python loop: add the diagonal, then repeat symmetric
/// closure, closure under every context action and one transitivity pass until nothing
/// new appears. As in Python, the transitivity pass walks a snapshot and tests membership
/// against the growing set.
fn cr_congruence_closure<T: Ord + Clone, C>(
    base_rel: &Rel<T>,
    act_fn: impl Fn(&C, &T) -> T,
    states: &[T],
    contexts: &[C],
) -> Rel<T> {
    let mut rel = base_rel.clone();
    for x in states {
        rel.insert((x.clone(), x.clone()));
    }
    loop {
        let mut new_pairs = rel.clone();
        for (x, y) in &rel {
            new_pairs.insert((y.clone(), x.clone()));
            for c in contexts {
                new_pairs.insert((act_fn(c, x), act_fn(c, y)));
            }
        }
        let snapshot: Vec<(T, T)> = new_pairs.iter().cloned().collect();
        for (x, y) in &snapshot {
            for z in states {
                if new_pairs.contains(&(y.clone(), z.clone())) {
                    new_pairs.insert((x.clone(), z.clone()));
                }
            }
        }
        if new_pairs.len() > rel.len() {
            rel = new_pairs;
        } else {
            return rel;
        }
    }
}

fn cr_is_congruent<T: Ord + Clone, C>(rel: &Rel<T>, act_fn: impl Fn(&C, &T) -> T, contexts: &[C]) -> bool {
    contexts.iter().all(|c| rel.iter().all(|(x, y)| rel.contains(&(act_fn(c, x), act_fn(c, y)))))
}

// --- DER-41: witness scan, interleave, guarded reentry ---
fn fr_scan<T: Clone>(accept_fn: impl Fn(&T) -> bool, witnesses: &[T]) -> Option<T> {
    witnesses.iter().find(|w| accept_fn(w)).cloned()
}

fn fr_interleave<T: Clone>(proposals: &[T], canonical: &[T]) -> Vec<T> {
    if canonical.is_empty() {
        return Vec::new();
    }
    if proposals.is_empty() {
        return canonical.to_vec();
    }
    let mut out = vec![proposals[0].clone(), canonical[0].clone()];
    out.extend(fr_interleave(&proposals[1..], &canonical[1..]));
    out
}

fn fr_guarded_step(anchor_a: &str, spent_a: i64, ceiling_a: i64, anchor_b: &str, spent_b: i64, ceiling_b: i64) -> bool {
    anchor_b == anchor_a && ceiling_b == ceiling_a && spent_b == spent_a + 1 && spent_b <= ceiling_b
}

// --- DER-42: total of a 1-cochain along a word ---
fn ghc_total_cochain<E>(phi: impl Fn(&E) -> i64, word: &[E]) -> i64 {
    word.iter().map(phi).sum()
}

// --- DER-43: section gluing ---
fn od_union_report<I, X, R>(owner: impl Fn(&X) -> I, sections: impl Fn(&I, &X) -> R, x: &X) -> R {
    sections(&owner(x), x)
}

fn od_compatible<I, X, R: PartialEq>(
    member: impl Fn(&I, &X) -> bool,
    sections: impl Fn(&I, &X) -> R,
    contexts: &[I],
    points: &[X],
) -> bool {
    for i in contexts {
        for j in contexts {
            for x in points {
                if member(i, x) && member(j, x) && sections(i, x) != sections(j, x) {
                    return false;
                }
            }
        }
    }
    true
}

fn od_restricts<I, X, R: PartialEq>(
    member: impl Fn(&I, &X) -> bool,
    sections: impl Fn(&I, &X) -> R,
    global_fn: impl Fn(&X) -> R,
    contexts: &[I],
    points: &[X],
) -> bool {
    for i in contexts {
        for x in points {
            if member(i, x) && global_fn(x) != sections(i, x) {
                return false;
            }
        }
    }
    true
}

// --- DER-44: observer model over words of integers ---
/// State `S`, profile `P`, context label `C`; input symbols are integers. The Python
/// `terminal` field is never called by any test and is not ported.
struct OriginalObserverModel<S, P, C> {
    initial: S,
    update: Box<dyn Fn(&i64, &S) -> S>,
    profile: Box<dyn Fn(&S) -> P>,
    context: Box<dyn Fn(&C, &[i64]) -> Vec<i64>>,
}

/// The part of the Python adapter dictionary that a test reads: the two derived maps and
/// the two slots the adapter leaves empty.
struct AdaptedObserver<'a, S, P> {
    history_reaccess: Box<dyn Fn(&[i64]) -> S + 'a>,
    presentation_report: Box<dyn Fn(&[i64]) -> P + 'a>,
    evaluator: Option<()>,
    policy: Option<()>,
}

impl<S: Clone, P, C> OriginalObserverModel<S, P, C> {
    fn reached(&self, word: &[i64]) -> S {
        rc_run(&self.update, word, self.initial.clone())
    }

    fn history_profile(&self, word: &[i64]) -> P {
        (self.profile)(&self.reached(word))
    }

    fn adapt_original(&self) -> AdaptedObserver<'_, S, P> {
        AdaptedObserver {
            history_reaccess: Box::new(move |w| self.reached(w)),
            presentation_report: Box::new(move |w| self.history_profile(w)),
            evaluator: None,
            policy: None,
        }
    }
}

fn ogo_o1_criterion<S: Clone, P: Ord, C>(observer: &OriginalObserverModel<S, P, C>, words: &[Vec<i64>]) -> bool {
    let profiles: BTreeSet<P> = words.iter().map(|w| observer.history_profile(w)).collect();
    profiles.len() > 1
}

fn ogo_o2_criterion<S: Clone, P: PartialEq, C>(
    observer: &OriginalObserverModel<S, P, C>,
    contexts: &[C],
    words: &[Vec<i64>],
) -> bool {
    for c in contexts {
        for w1 in words {
            for w2 in words {
                if observer.history_profile(w1) == observer.history_profile(w2)
                    && observer.history_profile(&(observer.context)(c, w1))
                        != observer.history_profile(&(observer.context)(c, w2))
                {
                    return true;
                }
            }
        }
    }
    false
}

// --- DER-45: exhibited cut and response costs ---
fn paf_exhibited_cut_valid<T>(relation: impl Fn(&T, &T) -> bool, first: &T, second: &T, carrier: &[T]) -> bool {
    relation(first, second) && carrier.iter().all(|x| !relation(x, x))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Response {
    UnaryMark,
    BinaryLink,
}

fn paf_item_cost(_response: Response) -> i64 {
    2
}

fn paf_arity_cost(response: Response) -> i64 {
    match response {
        Response::UnaryMark => 1,
        Response::BinaryLink => 2,
    }
}

// --- DER-46: context plugging and vertex cover ---
fn pcf_plug(d: i64, context: &[Option<i64>]) -> Vec<i64> {
    context.iter().map(|slot| slot.unwrap_or(d)).collect()
}

fn pcf_mask(d: i64, tup: &[i64]) -> Vec<Option<i64>> {
    tup.iter().map(|&x| if x == d { None } else { Some(x) }).collect()
}

fn pcf_recognizes(tup: &[i64], d: i64, context: &[Option<i64>]) -> bool {
    context.contains(&None) && pcf_plug(d, context) == tup
}

fn pcf_apart(tup: &[i64], a: i64, b: i64) -> bool {
    if a == b {
        return false;
    }
    tup.contains(&a) || tup.contains(&b)
}

fn pcf_covers(tup: &[i64], requirements: &[(i64, i64)]) -> bool {
    requirements.iter().all(|(a, b)| tup.contains(a) || tup.contains(b))
}

// --- DER-52: three-bit repair classes ---
type Bits3 = (bool, bool, bool);

fn lc_repair_class(x: Bits3, y: Bits3) -> bool {
    (x.2 == y.2) && ((x.0 ^ x.1) == (y.0 ^ y.1))
}

fn lc_complete_observer(x: Bits3) -> (bool, bool) {
    (x.0 ^ x.1, x.2)
}

fn lc_binary_decoder(r: (bool, bool)) -> Bits3 {
    (false, r.0, r.1)
}

fn lc_three_window_global_consistent(x0: bool, x1: bool, x2: bool) -> bool {
    (x0 == x1) && (x1 == x2) && (x2 != x0)
}

// --- DER-56: bridge obligation reductions ---
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Open,
    ControlOnly,
    Discharged,
}

fn bor_end_to_end5(statuses: &[Status]) -> bool {
    statuses.len() == 5 && statuses.iter().all(|s| *s == Status::Discharged)
}

fn bor_controls_run5(statuses: &[Status]) -> bool {
    statuses.len() == 5 && statuses.iter().all(|s| *s != Status::Open)
}

fn bor_wdp_pair_defect(adj: impl Fn(bool, bool) -> bool, u: bool, v: bool) -> bool {
    adj(u, v) || adj(v, u)
}

fn bor_step4_triv(p: (bool, bool)) -> (bool, bool) {
    (!p.0, p.1)
}

fn bor_step4_sheet(p: (bool, bool)) -> (bool, bool) {
    (!p.0, if p.0 { !p.1 } else { p.1 })
}

fn bor_two_orbit_weights(c1: i64, c2: i64) -> (i64, i64) {
    (c2 - c1, 2 * c1 - c2)
}

fn bor_shortcut_repair_visible(d: i64, dist: i64, rewired: bool) -> bool {
    let effective_dist = if rewired { 1 } else { dist };
    effective_dist <= 2 * d + 2
}

// ============================================================================
// SECTION 2: tests
// ============================================================================

// ---- Topology suites: DER-53, 54, 55, 57 (Python seed 42) ----

/// d1(d0(phi)) is zero on 50 sampled integer 0-cochains of K4.
#[test]
fn test_der53_cochain_coboundary_nilpotence() {
    let mut rng = SplitMix64::new(42);
    for _ in 0..50 {
        let phi = Cochain0::from_arr(rng.randints(-50, 50));
        assert_eq!(k4_d1(k4_d0(phi)), Cochain2::ZERO);
    }
}

/// d1(w + d0(phi)) = d1(w) on 50 sampled pairs.
#[test]
fn test_der53_cochain_gauge_invariance() {
    let mut rng = SplitMix64::new(42);
    for _ in 0..50 {
        let w = Cochain1::from_arr(rng.randints(-20, 20));
        let phi = Cochain0::from_arr(rng.randints(-20, 20));
        assert_eq!(k4_d1(k4_add1(w, k4_d0(phi))), k4_d1(w));
    }
}

/// d1(c * w) = c * d1(w) on 25 sampled pairs.
#[test]
fn test_der53_cochain_linear_scaling() {
    let mut rng = SplitMix64::new(42);
    for _ in 0..25 {
        let c = rng.randint(-10, 10);
        let w = Cochain1::from_arr(rng.randints(-20, 20));
        let expected = Cochain2::from_arr(k4_d1(w).to_arr().map(|x| c * x));
        assert_eq!(k4_d1(k4_smul1(c, w)), expected);
    }
}

/// The alternating face sum of d1(w) is zero on 50 sampled 1-cochains.
#[test]
fn test_der53_tetrahedral_bianchi_identity() {
    let mut rng = SplitMix64::new(42);
    for _ in 0..50 {
        let w = Cochain1::from_arr(rng.randints(-50, 50));
        assert_eq!(k4_bianchi_cycle_sum(k4_d1(w)), 0);
    }
}

/// One edge value appears on its two faces; the equilateral deficit depends on the degree.
#[test]
fn test_der53_regge_deficit_scaling_dichotomy() {
    let sixth = 60;
    let single_edge = Cochain1::from_arr([0, 0, 0, 5, 0, 0]);
    let f_single = k4_d1(single_edge);
    assert_eq!(f_single.f012, 5);
    assert_eq!(f_single.f123, 5);

    assert_eq!(equilateral_vertex_deficit(sixth, 3), 3 * sixth);
    assert_eq!(equilateral_vertex_deficit(sixth, 6), 0);
}

/// Deficit sums V * (6 - k) * sixth for the three triangulated Platonic solids are all
/// twelve sixth-turns. The vertex counts and degrees are inputs, not computed here.
#[test]
fn test_der53_platonic_triangulated_gauss_bonnet() {
    let sixth = 60;
    assert_eq!(4 * equilateral_vertex_deficit(sixth, 3), 12 * sixth);
    assert_eq!(6 * equilateral_vertex_deficit(sixth, 4), 12 * sixth);
    assert_eq!(12 * equilateral_vertex_deficit(sixth, 5), 12 * sixth);
}

/// Sign of the discrete interval at three spacings, and two lattice points with equal
/// Euclidean radius and unequal Manhattan distance.
#[test]
fn test_der53_causal_calibration_and_manhattan_anisotropy() {
    let c = 1;
    let (nt, nx) = (2, 3);
    assert_eq!(discrete_minkowski_interval(c, 2, 1, nt, nx), 7);
    assert_eq!(discrete_minkowski_interval(c, 3, 2, nt, nx), 0);
    assert_eq!(discrete_minkowski_interval(c, 1, 1, nt, nx), -5);

    assert_eq!(euclidean_sq_radius(3, 4), 25);
    assert_eq!(euclidean_sq_radius(5, 0), 25);
    assert_ne!(manhattan_steps(3, 4), manhattan_steps(5, 0));
    assert_eq!(manhattan_steps(3, 4), 7);
    assert_eq!(manhattan_steps(5, 0), 5);
}

/// The three diagnostic classes on four instances, and the ratio numerator.
#[test]
fn test_der54_window_diagnostic_trichotomy() {
    assert_eq!(classify_diag(0, 0), Diag::Exact);
    assert_eq!(classify_diag(0, 5), Diag::Exact);
    assert_eq!(classify_diag(3, 0), Diag::ClosedResidual);
    assert_eq!(classify_diag(2, 4), Diag::ActiveClosureFailure);

    assert_eq!(ratio_numerator(0, 0), None);
    assert_eq!(ratio_numerator(0, 5), None);
    assert_eq!(ratio_numerator(3, 0), Some(0));
    assert_eq!(ratio_numerator(2, 4), Some(4));
}

/// One instance where d1 after d0 vanishes, and one pair of maps (both the identity)
/// where two representatives of a class get different d1 values.
#[test]
fn test_der54_quotient_descent_and_representative_disagreement() {
    let d0_fn = |x: i64| (x, -x);
    let d1_fn = |p: (i64, i64)| p.0 + p.1;
    assert_eq!(d1_fn(d0_fn(17)), 0);

    let broken_d0 = |x: i64| x;
    let broken_d1 = |x: i64| x;
    let val_rep0 = broken_d1(0);
    let val_rep1 = broken_d1(broken_d0(1));
    assert_ne!(val_rep0, val_rep1);
}

/// Minimum of tri_cost over the cube [-3, 3]^3 is 2, attained at (0, 1, 1).
#[test]
fn test_der54_filled_triangle_tri_cost_minimizer() {
    let mut min_cost = i64::MAX;
    for x0 in -3..4 {
        for x1 in -3..4 {
            for x2 in -3..4 {
                min_cost = min_cost.min(tri_cost(x0, x1, x2));
            }
        }
    }
    assert_eq!(min_cost, 2);
    assert_eq!(tri_cost(0, 1, 1), 2);
    assert_eq!(classify_diag(min_cost, 2), Diag::ActiveClosureFailure);
}

/// Euler characteristics from counted faces.
///
/// Python: asserted `4 - 6 + 4 == 2` and three more sums of literals. Here the face
/// counts are computed: binomial coefficients for the simplex boundaries, and an
/// enumeration of the octahedron as the cross-polytope on six signed axis vertices
/// (an edge is a pair on different axes, a face a triple on three different axes).
#[test]
fn test_der55_higher_simplicial_euler_characteristics() {
    // k-faces of an n-vertex simplex: C(n, k + 1).
    let euler = |n: i64, top_dim: i64| -> i64 {
        (0..=top_dim).map(|k| if k % 2 == 0 { binomial(n, k + 1) } else { -binomial(n, k + 1) }).sum()
    };
    assert_eq!((binomial(4, 1), binomial(4, 2), binomial(4, 3)), (4, 6, 4));
    assert_eq!(euler(4, 2), 2); // hollow tetrahedron
    assert_eq!(euler(5, 3), 0); // pentachoron boundary
    assert_eq!(euler(5, 4), 1); // filled pentachoron

    let verts: Vec<(i64, i64)> = (0..3).flat_map(|axis| [(axis, 1), (axis, -1)]).collect();
    let mut edges = 0;
    let mut faces = 0;
    for i in 0..verts.len() {
        for j in i + 1..verts.len() {
            if verts[i].0 == verts[j].0 {
                continue;
            }
            edges += 1;
            for k in j + 1..verts.len() {
                if verts[k].0 != verts[i].0 && verts[k].0 != verts[j].0 {
                    faces += 1;
                }
            }
        }
    }
    assert_eq!((verts.len(), edges, faces), (6, 12, 8));
    assert_eq!(verts.len() as i64 - edges + faces, 2);
}

/// d2(d3(t)) = 0 on three values; the unit face has charge 1; a charge-zero 2-cochain is
/// the coboundary of the listed primitive.
#[test]
fn test_der55_tetrahedron_boundary_and_monopole_obstruction() {
    for t0 in [-15, 0, 22] {
        assert_eq!(tet_d2(tet_d3(t0)), TetChain1::ZERO);
    }

    let monopole = TetChain2::new(1, 0, 0, 0);
    assert_eq!(tet_bianchi_charge(monopole), 1);

    let exact_f = TetChain2::new(1, 1, 1, 1);
    assert_eq!(tet_bianchi_charge(exact_f), 0);
    assert_eq!(tet_coboundary_d1(prim_hollow_tet2(exact_f)), exact_f);
}

/// For F = (2, -1, 3, 0): |charge(F)| is at most the L1 norm of F - d1(w) on 50 sampled
/// w, with equality at the listed primitive.
#[test]
fn test_der55_hollow_tet_l1_weak_and_strong_duality() {
    let mut rng = SplitMix64::new(42);
    let f_target = TetChain2::new(2, -1, 3, 0);
    let q = tet_bianchi_charge(f_target).abs();
    for _ in 0..50 {
        let w = TetChain1::from_arr(rng.randints(-10, 10));
        assert!(tet_l1_norm2(f_target.sub(tet_coboundary_d1(w))) >= q);
    }
    let prim = prim_hollow_tet2(f_target);
    assert_eq!(tet_l1_norm2(f_target.sub(tet_coboundary_d1(prim))), q);
}

/// d3(d2(f)) = 0 on one sampled 2-cochain; one closed 3-cochain is d2 of the listed
/// primitive; the Cayley step matrix has orthogonal columns of squared norm (1 + w^2)^2.
#[test]
fn test_der55_pentachoron_exactness_and_cayley_isometry() {
    let mut rng = SplitMix64::new(42);
    let fc = PentCochain2::from_arr(rng.randints(-20, 20));
    assert_eq!(pent_d3(pent_d2(fc)), 0);

    let c3 = PentCochain3 { t0123: 1, t0124: -2, t0134: 3, t0234: -1, t1234: -1 };
    assert_ne!(pent_d3(c3), 0);
    let c3_bal = PentCochain3 { t0123: 1, t0124: 2, t0134: 3, t0234: 4, t1234: 2 };
    assert_eq!(pent_d3(c3_bal), 0);
    assert_eq!(pent_d2(prim_pentachoron3(c3_bal)), c3_bal);

    for w in [-3i64, -1, 0, 1, 2, 4] {
        let mat = cayley_step(w);
        let norm_col0 = mat[0][0].pow(2) + mat[1][0].pow(2);
        let norm_col1 = mat[0][1].pow(2) + mat[1][1].pow(2);
        let dot_cols = mat[0][0] * mat[0][1] + mat[1][0] * mat[1][1];
        let expected_sq = (1 + w * w).pow(2);
        assert_eq!(norm_col0, expected_sq);
        assert_eq!(norm_col1, expected_sq);
        assert_eq!(dot_cols, 0);
    }
}

/// On one word, the schedule runs at supply 2 and is refused at supply 1, in agreement
/// with the prefix-safety predicate.
#[test]
fn test_der57_guarded_schedule_prefix_safety() {
    let word1 = [false, true, false, false, true, true];
    assert!(is_prefix_safe(2, &word1));
    assert_eq!(run_guarded_schedule(2, &word1), Some(2));

    assert!(!is_prefix_safe(1, &word1));
    assert_eq!(run_guarded_schedule(1, &word1), None);
}

/// One word with an early finish that runs at supply 2 and is refused at supply 1.
#[test]
fn test_der57_early_finish_countermodels() {
    let counter_word = [false, false, true, false, true, true];
    assert!(early_finish(&counter_word));

    assert!(is_prefix_safe(2, &counter_word));
    assert_eq!(run_guarded_schedule(2, &counter_word), Some(2));

    assert!(!is_prefix_safe(1, &counter_word));
    assert_eq!(run_guarded_schedule(1, &counter_word), None);
}

// ---- Algebra suites: DER-60, 61 (Python seed 1337) ----

/// Identity, commutativity and associativity of multiset sum on three instances.
#[test]
fn test_der60_alternative_commutative_monoid_laws() {
    let a = Alternative::from_generators(&["x", "y", "x"]);
    let b = Alternative::from_generators(&["y", "z"]);
    let c = Alternative::from_generators(&["w", "x"]);

    assert_eq!(a.add(&Alternative::zero()), a);
    assert_eq!(Alternative::zero().add(&a), a);
    assert_eq!(a.add(&b), b.add(&a));
    assert_eq!(a.add(&b).add(&c), a.add(&b.add(&c)));

    let raw1 = Alternative::from_generators(&["alpha", "beta", "gamma"]);
    let raw2 = Alternative::from_generators(&["gamma", "alpha", "beta"]);
    assert_eq!(raw1, raw2);
}

/// Group laws on two signed multisets, and the canonical difference has disjoint supports
/// and reconstructs the element.
#[test]
fn test_der60_signed_grothendieck_group_completion() {
    let s1 = Signed::from_difference(
        &Alternative::from_generators(&["a", "a", "b"]),
        &Alternative::from_generators(&["b", "c"]),
    );
    let s2 =
        Signed::from_difference(&Alternative::from_generators(&["c", "d"]), &Alternative::from_generators(&["a"]));

    assert_eq!(s1.add(&Signed::zero()), s1);
    assert_eq!(s1.add(&s1.neg()), Signed::zero());
    assert_eq!(s1.neg().neg(), s1);
    assert_eq!(s1.add(&s2), s2.add(&s1));

    let (pos_can, neg_can) = s1.to_canonical_difference();
    assert!(pos_can.counts.keys().all(|k| !neg_can.counts.contains_key(k)));
    assert_eq!(Signed::from_difference(&pos_can, &neg_can), s1);
}

/// Left and right distribution of the tensor product on unit generators, and zero
/// annihilation.
#[test]
fn test_der60_biadditive_tensor_product_and_factorization() {
    let a1 = Signed::unit("x1");
    let a2 = Signed::unit("x2");
    let b1 = Signed::unit("y1");
    let b2 = Signed::unit("y2");

    assert_eq!(tensor_product(&a1.add(&a2), &b1), tensor_product(&a1, &b1).add(&tensor_product(&a2, &b1)));
    assert_eq!(tensor_product(&a1, &b1.add(&b2)), tensor_product(&a1, &b1).add(&tensor_product(&a1, &b2)));

    assert_eq!(tensor_product(&Signed::<&str>::zero(), &b1), Signed::zero());
    assert_eq!(tensor_product(&a1, &Signed::<&str>::zero()), Signed::zero());
}

/// Total of the additive pair cost over (x1 + x2) tensor y1 is 12.
#[test]
fn test_der60_independent_subsystem_tensor_cost_additivity() {
    let cost_x = BTreeMap::from([("x1", 3), ("x2", 5)]);
    let cost_y = BTreeMap::from([("y1", 2), ("y2", 7)]);
    let pair_cost = |pair: &(&str, &str)| cost_x[pair.0] + cost_y[pair.1];

    let t = tensor_product(&Signed::unit("x1").add(&Signed::unit("x2")), &Signed::unit("y1"));
    let eval_total: i64 = t.pairs().map(|(gen, count)| count * pair_cost(&gen)).sum();
    assert_eq!(eval_total, 12);
}

/// Applying the extended generator involution twice returns the element (one instance).
#[test]
fn test_der61_generator_involution_and_signed_homomorphism() {
    let inv_fn = |g: &&'static str| match *g {
        "g1" => "g2",
        "g2" => "g1",
        other => other,
    };
    let s = Signed::from_difference(
        &Alternative::from_generators(&["g1", "g3"]),
        &Alternative::from_generators(&["g2"]),
    );
    let s_dagger = signed_dagger(inv_fn, &s);
    assert_eq!(signed_dagger(inv_fn, &s_dagger), s);
}

type Edge = (&'static str, &'static str);

fn transpose_dagger(e: &Edge) -> Edge {
    (e.1, e.0)
}

/// Path concatenation of directed edges; non-composable pairs go to a sink generator.
fn compose_rel(e1: &Edge, e2: &Edge) -> Edge {
    if e1.1 != e2.0 {
        return ("⊥", "⊥");
    }
    (e1.0, e2.1)
}

/// dagger(R ; S) = dagger(S) ; dagger(R) on the edges (A, B) and (B, C).
#[test]
fn test_der61_relational_contra_involutive_composition() {
    let r: Signed<Edge> = Signed::unit(("A", "B"));
    let s: Signed<Edge> = Signed::unit(("B", "C"));

    let forward_dagger = signed_dagger(transpose_dagger, &extend_binary(compose_rel, &r, &s));
    let r_dag = signed_dagger(transpose_dagger, &r);
    let s_dag = signed_dagger(transpose_dagger, &s);
    let reverse_comp = extend_binary(compose_rel, &s_dag, &r_dag);

    assert_eq!(forward_dagger, reverse_comp);
}

/// On 100 sampled signed states: the observed pairing <s, s> is non-negative, and zero
/// exactly when the observation is the zero vector.
#[test]
fn test_der61_discrete_gram_pairing_positive_semidefinite() {
    let mut rng = SplitMix64::new(1337);
    let obs_fn = |g: &&str| match *g {
        "a" => (2, -1),
        "b" => (1, 3),
        _ => (0, 0),
    };
    for _ in 0..100 {
        let ka = rng.randint(-5, 5);
        let kb = rng.randint(-5, 5);
        let kc = rng.randint(-5, 5);
        let s = Signed::from_pairs([("a", ka), ("b", kb), ("c", kc)]);
        let pairing = observer_pairing(obs_fn, &s, &s);
        assert!(pairing >= 0);
        if observe_signed(obs_fn, &s) == (0, 0) {
            assert_eq!(pairing, 0);
        } else {
            assert!(pairing > 0);
        }
    }
}

/// Two states with equal observation have a difference of zero pairing (one instance).
#[test]
fn test_der61_observed_indiscernibility_null_difference() {
    let obs_fn = |g: &&str| match *g {
        "x" => (3, 1),
        "y" => (1, -2),
        _ => (0, 0),
    };
    let s1 = Signed::unit("x").add(&Signed::unit("y"));
    let s2 = Signed::unit("x").add(&Signed::unit("y")).add(&Signed::unit("z"));

    assert_eq!(observe_signed(obs_fn, &s1), observe_signed(obs_fn, &s2));
    let diff = s1.sub(&s2);
    assert_eq!(observer_pairing(obs_fn, &diff, &diff), 0);
}

/// No integer in [-500, 500] squares to -1, and x^2 and 2x^2 are two non-negative forms
/// that differ at 1.
#[test]
fn test_der61_negative_non_selection_boundaries() {
    for j in -500i64..=500 {
        assert_ne!(j * j, -1);
    }
    let q1 = |x: i64| x * x;
    let q2 = |x: i64| 2 * x * x;
    assert!(q1(3) >= 0);
    assert!(q2(3) >= 0);
    assert_ne!(q1(1), q2(1));
}

// ---- Transport suites: DER-47, 48, 50, 51, 58, 59, 62..75 ----
// Python seeds this class with 2026 but none of its tests draws a sample.

/// Root column zeroing, invariance under one gradient shift, and one preserved 3-cycle sum.
#[test]
fn test_der47_root_gauge_normalization_properties() {
    let vertices = [0, 1, 2, 3];
    let root = 0;
    let raw_table: Table = BTreeMap::from([
        ((0, 1), 2),
        ((1, 0), -2),
        ((1, 2), 3),
        ((2, 1), -3),
        ((2, 0), -5),
        ((0, 2), 5),
        ((0, 3), 1),
        ((3, 0), -1),
        ((1, 3), 4),
        ((3, 1), -4),
    ]);

    let norm = tree_normal_table(root, &raw_table, &vertices);
    for x in [1, 2, 3] {
        assert_eq!(norm[&(x, root)], 0);
    }

    let g = BTreeMap::from([(0, 10), (1, -5), (2, 7), (3, 14)]);
    let shifted = tree_shift_table(&raw_table, &g, &vertices);
    assert_eq!(tree_normal_table(root, &shifted, &vertices), norm);

    let cycle_raw = raw_table[&(0, 1)] + raw_table[&(1, 2)] + table_get(&raw_table, 2, 0);
    let cycle_norm = norm[&(0, 1)] + norm[&(1, 2)] + table_get(&norm, 2, 0);
    assert_eq!(cycle_raw, cycle_norm);
}

/// Values of the geometric sum and the two majorants, and support count at most
/// coefficient mass on one integer vector.
#[test]
fn test_der48_sparse_chain_transport_bounds() {
    let d = 3;
    assert_eq!(geometric_sum(d, 0), 0);
    assert_eq!(geometric_sum(d, 1), 1);
    assert_eq!(geometric_sum(d, 3), 1 + 3 + 9);

    assert_eq!(rank_majorant(4), 6);
    assert_eq!(branching_majorant(0), 5);

    let coeffs = [0, -3, 0, 1, 4, 0, -2];
    assert!(nonzero_count(&coeffs) <= coefficient_mass(&coeffs));
    assert_eq!(nonzero_count(&coeffs), 4);
    assert_eq!(coefficient_mass(&coeffs), 10);
}

/// Two 4-cycle cochains with equal sum, L1 norm and sum of squares get different weighted
/// L1 norms under the masses (2, 1, 2, 1).
///
/// Python: the first block is described as a token collision of a "fresh label" rule on
/// the label list [1]; that rule is not modelled. What is computed is that max + 1 is 2
/// and that 1 is already present. The check that max + 1 is absent is added here.
#[test]
fn test_der50_batch9_token_collision_and_4cycle_cochain() {
    let current_labels = [1];
    let fresh_max_plus_one = current_labels.iter().max().unwrap() + 1;
    assert_eq!(fresh_max_plus_one, 2);
    assert!(current_labels.contains(&1));
    assert!(!current_labels.contains(&fresh_max_plus_one));

    let s_val = 4;
    let c_even = Cochain4 { e0: s_val, e1: 0, e2: 0, e3: 0 };
    let c_odd = Cochain4 { e0: 0, e1: s_val, e2: 0, e3: 0 };

    assert_eq!(c_even.holonomy(), s_val);
    assert_eq!(c_odd.holonomy(), s_val);
    assert_eq!(c_even.l1_unweighted(), s_val);
    assert_eq!(c_odd.l1_unweighted(), s_val);
    assert_eq!(c_even.gamma2_sumsq(), s_val.pow(2));
    assert_eq!(c_odd.gamma2_sumsq(), s_val.pow(2));

    assert_eq!(c_even.l1_weighted(2, 1, 2, 1), 2 * s_val);
    assert_eq!(c_odd.l1_weighted(2, 1, 2, 1), s_val);
}

/// Filled triangle: y = (1, 1, -1) annihilates d0 f on three instances, pairs to 2 with
/// delta = (1, 1, 0), and f* = (0, 1, 0) leaves an L1 residual of 2.
#[test]
fn test_der51_filled_triangle_strong_duality() {
    let delta = TriEdges { e01: 1, e12: 1, e02: 0 };
    let y = TriEdges { e01: 1, e12: 1, e02: -1 };

    for (f0, f1, f2) in [(0, 1, 2), (5, -3, 8), (-10, 0, 4)] {
        assert_eq!(y.dot(tri_d0_map(f0, f1, f2)), 0);
    }

    let dual_val = y.dot(delta);
    assert_eq!(dual_val, 2);

    let d0_opt = tri_d0_map(0, 1, 0).to_arr();
    let d = delta.to_arr();
    let primal_val: i64 = (0..3).map(|e| (d[e] - d0_opt[e]).abs()).sum();
    assert_eq!(primal_val, 2);
    assert_eq!(primal_val, dual_val);
}

/// A countdown from height 5 takes at most 6 steps, and 1/3 + 1/6 + 1/2 = 1 exactly.
#[test]
fn test_der58_foundational_bridges_refinement_height_bounds() {
    let height = 5;
    let mut steps = 0;
    let mut curr = height;
    while curr > 0 {
        curr -= 1;
        steps += 1;
    }
    assert!(steps <= height + 1);

    let frac = |n: i64, d: i64| BigRational::new(BigInt::from(n), BigInt::from(d));
    let total: BigRational = [frac(1, 3), frac(1, 6), frac(1, 2)].into_iter().sum();
    assert_eq!(total, BigRational::one());
}

/// One readout with a right inverse, and one pair of maps on 0..20 where the zero set of
/// the first lies in the zero set of the second.
#[test]
fn test_der59_observer_adapter_completeness_and_kernel_inclusion() {
    let pi = [0usize, 1, 0];
    let section = [0usize, 1];
    for y in [0usize, 1] {
        assert_eq!(pi[section[y]], y);
    }

    let l_map = |x: i64| x % 2;
    let m_map = |x: i64| (x % 2) * 4;
    for val in 0..20 {
        if l_map(val) == 0 {
            assert_eq!(m_map(val), 0);
        }
    }
}

type Mat2 = [[i64; 2]; 2];

fn mat2_mul(a: Mat2, b: Mat2) -> Mat2 {
    std::array::from_fn(|r| std::array::from_fn(|c| a[r][0] * b[0][c] + a[r][1] * b[1][c]))
}

/// Gaussian integer product and norm multiplicativity on one pair; 2a^2 != b^2 for
/// 1 <= a < 50, 1 <= b < 100; XZ + ZX = 0; and the three qubit bases Z, X, Y have every
/// cross-basis overlap (24 ordered vector pairs) equal to 1/2.
///
/// Python: XZ and ZX were written down as literals, and the overlap claim was the
/// assertion `Fraction(1, 2) == Fraction(2, 4)`. Here XZ and ZX are computed from X and
/// Z, and each overlap |<a|b>|^2 / (|a|^2 |b|^2) is computed exactly from unnormalized
/// Gaussian-integer vectors.
#[test]
fn test_der62_gaussian_integer_hadamard_irrationality_and_mub() {
    let z1 = GaussianInt::new(1, 2);
    let z2 = GaussianInt::new(3, -1);
    let prod = z1.mul(z2);
    assert_eq!(prod, GaussianInt::new(5, 5));
    assert_eq!(prod.norm_sq(), z1.norm_sq() * z2.norm_sq());

    for a in 1i64..50 {
        for b in 1i64..100 {
            assert_ne!(2 * a * a, b * b);
        }
    }

    let x: Mat2 = [[0, 1], [1, 0]];
    let z: Mat2 = [[1, 0], [0, -1]];
    let (xz, zx) = (mat2_mul(x, z), mat2_mul(z, x));
    let sum_mat: Mat2 = std::array::from_fn(|r| std::array::from_fn(|c| xz[r][c] + zx[r][c]));
    assert_eq!(sum_mat, [[0, 0], [0, 0]]);

    const G: fn(i64, i64) -> GaussianInt = GaussianInt::new;
    let bases: [[[GaussianInt; 2]; 2]; 3] = [
        [[G(1, 0), G(0, 0)], [G(0, 0), G(1, 0)]],  // |0>, |1>
        [[G(1, 0), G(1, 0)], [G(1, 0), G(-1, 0)]], // |+>, |-> (unnormalized)
        [[G(1, 0), G(0, 1)], [G(1, 0), G(0, -1)]], // |+i>, |-i> (unnormalized)
    ];
    let inner = |a: &[GaussianInt; 2], b: &[GaussianInt; 2]| a[0].conj().mul(b[0]).add(a[1].conj().mul(b[1]));
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    let mut overlaps = 0;
    for p in 0..3 {
        for q in 0..3 {
            if p == q {
                continue;
            }
            for a in &bases[p] {
                for b in &bases[q] {
                    let (aa, bb) = (inner(a, a), inner(b, b));
                    assert_eq!((aa.im, bb.im), (0, 0));
                    let overlap =
                        BigRational::new(BigInt::from(inner(a, b).norm_sq()), BigInt::from(aa.re * bb.re));
                    assert_eq!(overlap, half);
                    overlaps += 1;
                }
            }
        }
    }
    assert_eq!(overlaps, 24);
}

/// Powers of i in the Gaussian integers: i^2 = -1, i^3 = -i, i^4 = 1.
#[test]
fn test_der63_complex_tensor_balancing_z4_action() {
    let unit_i = GaussianInt::new(0, 1);
    let i2 = unit_i.mul(unit_i);
    let i3 = i2.mul(unit_i);
    let i4 = i3.mul(unit_i);
    assert_eq!(i2, GaussianInt::new(-1, 0));
    assert_eq!(i3, GaussianInt::new(0, -1));
    assert_eq!(i4, GaussianInt::new(1, 0));
}

/// One 3-cycle sum is unchanged by root normalization.
#[test]
fn test_der64_marked_gauge_transport_3cycle_invariance() {
    let verts = [0, 1, 2];
    let edges: Table = BTreeMap::from([((0, 1), 7), ((1, 2), -4), ((2, 0), 2)]);
    let h_orig = edges[&(0, 1)] + edges[&(1, 2)] + edges[&(2, 0)];
    let norm = tree_normal_table(0, &edges, &verts);
    let h_norm = norm[&(0, 1)] + norm[&(1, 2)] + norm[&(2, 0)];
    assert_eq!(h_orig, h_norm);
}

/// Five small arithmetic instances carrying the labels DER-65 to DER-69. Each computes
/// only what its line shows (a parity, a dot product, a remainder identity, a filter, a
/// sign test); none models the named node beyond that.
///
/// Python: the dot product was compared with the same expression written out again; here
/// it is compared with its value, -6.
#[test]
fn test_der65_to_der69_discrete_structural_invariants() {
    // DER-65 label: parity of a list of plaquette bits.
    let plaquettes = [1, 1, 0, 1];
    assert_eq!(plaquettes.iter().sum::<i64>() % 2, 1);

    // DER-66 label: one dot product.
    let constraints = [3, -2, 5];
    let coeffs = [1, 2, -1];
    let eval_con: i64 = constraints.iter().zip(&coeffs).map(|(c, x)| c * x).sum();
    assert_eq!(eval_con, -6);

    // DER-67 label: reduction mod 8 then mod 4 equals reduction mod 4, at 6.
    let (k1, k2) = (4, 8);
    assert_eq!(6 % k1, (6 % k2) % k1);

    // DER-68 label: the even members of 0..5.
    let subset_section: Vec<i64> = (0..5).filter(|x| x % 2 == 0).collect();
    assert_eq!(subset_section, [0, 2, 4]);

    // DER-69 label: an all-non-negative test on two reports.
    let obs_eval = |report: &[i64]| report.iter().all(|r| *r >= 0);
    assert!(obs_eval(&[1, 2, 0]));
    assert!(!obs_eval(&[1, -1, 0]));
}

/// Potential n + r + s + 2l and mass r + s + l on three listed totals.
#[test]
fn test_der70_admission_count_potential_and_mass_monotonicity() {
    let t0 = AdmissionTotals { n: 0, r: 0, s: 0, l: 0 };
    assert_eq!(t0.potential(), 0);
    assert_eq!(t0.mass(), 0);

    let t1 = AdmissionTotals { n: 0, r: 1, s: 0, l: 0 };
    assert_eq!(t1.potential(), 1);
    assert_eq!(t1.mass(), 1);
    assert!(t1.potential() <= t0.potential() + 1);
    assert!(t0.mass() <= t1.mass());

    let t2 = AdmissionTotals { n: 1, r: 0, s: 0, l: 1 };
    assert_eq!(t2.potential(), 3);
    assert_eq!(t2.mass(), 1);
}

/// An edit of size 3 shifts a cycle sum by 3 when the edited edge is on the cycle and by
/// 0 when it is not (membership lookup only).
#[test]
fn test_der71_balance_preserving_edits() {
    let delta = 3;
    let cycle_edges: BTreeSet<(&str, &str)> = BTreeSet::from([("0", "1"), ("1", "2"), ("2", "0")]);
    let holonomy_shift = if cycle_edges.contains(&("0", "1")) { delta } else { 0 };
    assert_eq!(holonomy_shift, 3);
    let holonomy_shift_unrelated = if cycle_edges.contains(&("3", "4")) { delta } else { 0 };
    assert_eq!(holonomy_shift_unrelated, 0);
}

/// K_d(n) = n + d n (n - 1) / 2 at n = 3 for d = 1, 2, 4.
#[test]
fn test_der72_carrier_dimension_and_batch10_replay() {
    let kd = |d: i64, n: i64| n + d * n * (n - 1) / 2;
    assert_eq!(kd(1, 3), 6);
    assert_eq!(kd(2, 3), 9);
    assert_eq!(kd(4, 3), 15);
}

/// The product 9 * 2 * 2 * 4 is 144, and a three-input conjunction is false when one
/// input is false.
///
/// Python: also asserted `1 <= 1` under the label DER-73 and `64 < 108 < 144` on quoted
/// engine counts. Those compare literals with literals and are dropped; nothing here
/// counts engines or round steps.
#[test]
fn test_der73_to_der75_batches_and_governance_closure() {
    let factors = [9, 2, 2, 4];
    assert_eq!(factors.iter().product::<i64>(), 144);

    let gov_enforce = |rcpt: bool, pol: bool, jur: bool| rcpt && pol && jur;
    assert!(gov_enforce(true, true, true));
    assert!(!gov_enforce(true, false, true));
    assert!(!gov_enforce(false, true, true));
}

// ---- Hand-written negative controls (Python class TestWDPLayer6MutationRegressions) ----

/// Flipping the last sign of the alternating face sum gives a non-zero value on one d1(w).
#[test]
fn test_mutation1_der53_bianchi_sign_flip_fails_closed() {
    let w = Cochain1::from_arr([1, -2, 3, 4, -1, 2]);
    let f = k4_d1(w);
    assert_eq!(k4_bianchi_cycle_sum(f), 0);
    let mutated_bianchi = f.f012 - f.f013 + f.f023 + f.f123;
    assert_ne!(mutated_bianchi, 0);
}

/// With d0(a) = (a, a) and d1(p) = p0 + p1, d1(d0(1)) is not zero.
#[test]
fn test_mutation2_der54_broken_chain_condition_descent_failure() {
    let broken_d0 = |a: i64| (a, a);
    let broken_d1 = |p: (i64, i64)| p.0 + p.1;
    assert_ne!(broken_d1(broken_d0(1)), 0);
}

/// Flipping the sign of t0124 in d3 gives a non-zero value on one d2(f).
#[test]
fn test_mutation3_der55_pentachoron_sign_flip_breaks_exactness() {
    let fc = PentCochain2::from_arr([1, 2, -1, 3, 0, 4, -2, 1, 5, -3]);
    let g = pent_d2(fc);
    assert_eq!(pent_d3(g), 0);
    let mutated_pent_d3 = g.t1234 - g.t0234 + g.t0134 + g.t0124 + g.t0123;
    assert_ne!(mutated_pent_d3, 0);
}

/// A start event at supply 0 is refused.
#[test]
fn test_mutation4_der57_capacity_underflow_guard_refusal() {
    assert_eq!(count_step(0, false), None);
}

/// With an absorbing element z, x + z = y + z for all x, y in {1, 2, 3}.
#[test]
fn test_mutation5_der60_absorbing_element_collapses_grothendieck_group() {
    let monoid_elements = [1i64, 2, 3];
    let absorbing = 999_999i64;
    let add_absorb = |x: i64, y: i64| if x == absorbing || y == absorbing { absorbing } else { x + y };
    let is_equiv = |a: i64, b: i64| add_absorb(a, absorbing) == add_absorb(b, absorbing);
    assert!(monoid_elements.iter().all(|&x| monoid_elements.iter().all(|&y| is_equiv(x, y))));
}

/// Composing the daggers in the unreversed order gives a different result on the edges
/// (A, B) and (B, C).
#[test]
fn test_mutation6_der61_omitting_order_reversal_in_dagger_composition() {
    let r: Signed<Edge> = Signed::unit(("A", "B"));
    let s: Signed<Edge> = Signed::unit(("B", "C"));

    let actual_dagger = signed_dagger(transpose_dagger, &extend_binary(compose_rel, &r, &s));
    let r_dag = signed_dagger(transpose_dagger, &r);
    let s_dag = signed_dagger(transpose_dagger, &s);
    let mutated_wrong_order = extend_binary(compose_rel, &r_dag, &s_dag);

    assert_ne!(actual_dagger, mutated_wrong_order);
}

/// A potential that returns 5 at the root leaves a non-zero root column in the normal
/// table.
///
/// Python: only asserted that the corrupted potential returns its own literal 5 at the
/// root. That is kept, and the effect on the normal table (the property named in the
/// Python docstring) is computed as well.
#[test]
fn test_mutation7_der47_corrupted_root_potential_breaks_normalization() {
    let table: Table = BTreeMap::from([((0, 1), 4), ((1, 0), -4), ((0, 0), 0)]);
    assert_eq!(tree_potential(0, &table, 0), 0);
    let corrupted_potential = |root: i64, tab: &Table, x: i64| if x == root { 5 } else { table_get(tab, x, root) };
    assert_ne!(corrupted_potential(0, &table, 0), 0);

    let good = tree_normal_table(0, &table, &[0, 1]);
    let bad = normal_table_with(|x| corrupted_potential(0, &table, x), &table, &[0, 1]);
    assert_eq!(good[&(1, 0)], 0);
    assert_ne!(bad[&(1, 0)], 0);
}

/// The certificate (1, 0, -1) pairs with delta = (1, 1, 0) to a value other than 2.
#[test]
fn test_mutation8_der51_perturbed_dual_certificate_destroys_gap_equality() {
    let delta = TriEdges { e01: 1, e12: 1, e02: 0 };
    let y_true = TriEdges { e01: 1, e12: 1, e02: -1 };
    assert_eq!(y_true.dot(delta), 2);

    let y_mut = TriEdges { e01: 1, e12: 0, e02: -1 };
    assert_ne!(y_mut.dot(delta), 2);
}

// ---- Foundations and bridges: DER-31, 32, 34..46, 52, 56 ----

/// Partial replay on two words, and the vertex boundary of a path and of a 3-cycle.
#[test]
fn test_der31_generative_history_compression_replay_and_telescoping_boundary() {
    let step_fn = |s: &i64, ev: &i64| if s + ev <= 5 { Some(s + ev) } else { None };
    assert_eq!(ghc_replay(step_fn, &[1, 2, 1], 0), Some(4));
    assert_eq!(ghc_replay(step_fn, &[2, 4], 0), None);

    let path_edges = [(0, 1), (1, 2), (2, 3)];
    assert_eq!(ghc_vertex_boundary(&path_edges, 0), -1);
    assert_eq!(ghc_vertex_boundary(&path_edges, 1), 0);
    assert_eq!(ghc_vertex_boundary(&path_edges, 2), 0);
    assert_eq!(ghc_vertex_boundary(&path_edges, 3), 1);
    let cycle_edges = [(0, 1), (1, 2), (2, 0)];
    for v in [0, 1, 2] {
        assert_eq!(ghc_vertex_boundary(&cycle_edges, v), 0);
    }
}

/// With a step function that ignores the root supply event, replay with the event put in
/// front equals plain replay, on one accepted and one refused word.
///
/// Python: also asserted the constant `LITERAL_ROOT == "<>"` against its own definition;
/// dropped. The first rooted event is still compared with the expected string.
#[test]
fn test_der32_genesis_construction_literal_root_and_commutation() {
    let step_fn = |state: &i64, ev: &String| match ev.as_str() {
        "supply:<>" => Some(*state),
        "inc" => Some(state + 1),
        _ => None,
    };
    let supply_fn = |mark: &str| format!("supply:{mark}");
    let word = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<String>>();

    let (rooted, res_rooted, res_plain) = gc_literal_root_replay(step_fn, supply_fn, &word(&["inc", "inc"]), 0);
    assert_eq!(rooted[0], "supply:<>");
    assert_eq!(res_rooted, Some(2));
    assert_eq!(res_rooted, res_plain);

    let (_, ref_rooted, ref_plain) = gc_literal_root_replay(step_fn, supply_fn, &word(&["inc", "fail", "inc"]), 0);
    assert_eq!(ref_rooted, None);
    assert_eq!(ref_rooted, ref_plain);
}

/// Horizon relations of the size-5 sharp chain: reflexive at depth 3, 0 and 1 related at
/// depth 0 and separated at depth 3, and R_3 = R_4 on all 25 pairs.
#[test]
fn test_der34_finite_distinction_horizon_and_sharp_m5_bound() {
    let obs = |s: i64| fd_sharp_observe(5, s);
    let upd = |s: i64, sym: i64| fd_sharp_update(5, s, sym);
    let alphabet = [0];

    for s in 0..5 {
        assert!(fd_related(&obs, &upd, &alphabet, 3, s, s));
    }
    assert!(fd_related(&obs, &upd, &alphabet, 0, 0, 1));
    assert!(!fd_related(&obs, &upd, &alphabet, 3, 0, 1));
    assert!(!fd_related(&obs, &upd, &alphabet, 3, 0, 4));

    for s in 0..5 {
        for t in 0..5 {
            assert_eq!(fd_related(&obs, &upd, &alphabet, 3, s, t), fd_related(&obs, &upd, &alphabet, 4, s, t));
        }
    }
}

/// Two-sided refinement on a 4-state system with one deadlocked state: the listed pairs
/// split at depths 1 and 2, and depth 2 equals depth 3.
#[test]
fn test_der35_relational_retention_strong_bisimulation_refinement() {
    let states = [0, 1, 2, 3];
    let labels = ["a"];
    let edges: BTreeSet<(&str, i64, i64)> = BTreeSet::from([("a", 0, 1), ("a", 1, 1), ("a", 2, 3)]);
    let step_rel = |lbl: &&str, x: i64, y: i64| edges.contains(&(*lbl, x, y));
    let report = |_: i64| 0;

    let r1 = rr_approximation(&step_rel, &report, 1, &states, &labels);
    let r2 = rr_approximation(&step_rel, &report, 2, &states, &labels);
    let r3 = rr_approximation(&step_rel, &report, 3, &states, &labels);

    assert!(r1.contains(&(0, 2)));
    assert!(!r1.contains(&(0, 3)));
    assert!(!r2.contains(&(0, 2)));
    assert!(r2.contains(&(0, 1)));
    assert_eq!(r2, r3);
}

/// A reflexive symmetric tolerance on {a, b, c} under which word compatibility holds for
/// (a, b) and (b, c) and fails for (a, c).
#[test]
fn test_der36_retention_choices_and_nontransitive_tolerance_countermodel() {
    let reports = ['a', 'b', 'c'];
    for r in reports {
        assert!(rc_nontransitive_tolerance(r, r));
    }
    for x in reports {
        for y in reports {
            assert_eq!(rc_nontransitive_tolerance(x, y), rc_nontransitive_tolerance(y, x));
        }
    }

    let id_upd = |_i: &i64, s: &char| *s;
    let readout = |s: &char| *s;
    let words: Vec<Vec<i64>> = vec![vec![], vec![0], vec![0, 0]];
    assert!(rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, &words, &'a', &'b'));
    assert!(rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, &words, &'b', &'c'));
    assert!(!rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, &words, &'a', &'c'));
}

/// Matrix push equals fiber push on all 16 index pairs of one identification, with two
/// listed values.
#[test]
fn test_der37_source25_pair_transport_matrix_equals_fiber_push() {
    let vertices = [0, 1, 2, 3];
    let q = |v: i64| s25_identification_map(1, 2, v);
    let raw_table: Table =
        BTreeMap::from([((0, 1), 2), ((0, 2), 3), ((1, 1), 1), ((1, 2), 4), ((2, 1), 5), ((2, 3), 6), ((3, 0), 7)]);
    let table_fn = |x: i64, y: i64| table_get(&raw_table, x, y);

    for i in 0..4 {
        for j in 0..4 {
            assert_eq!(
                s25_matrix_push(&vertices, &q, &table_fn, i, j),
                s25_fiber_push(&vertices, &q, &table_fn, i, j)
            );
        }
    }
    assert_eq!(s25_matrix_push(&vertices, &q, &table_fn, 0, 1), 5);
    assert_eq!(s25_matrix_push(&vertices, &q, &table_fn, 1, 1), 10);
}

/// Repair by an even shift: 3 to 7 is a repair and 3 to 6 is not, before and after
/// scaling by 3.
#[test]
fn test_der38_cochain_transport_naturality_and_retraction_reflection() {
    let add_fn = |a: i64, b: i64| a + b;
    let d_fn = |r: i64| 2 * r;

    assert!(ct_repairs(add_fn, d_fn, -10..11, 3, 7));
    assert!(!ct_repairs(add_fn, d_fn, -10..11, 3, 6));

    let f1 = |c: i64| 3 * c;
    assert!(ct_repairs(add_fn, d_fn, -30..31, f1(3), f1(7)));

    let up = |c: i64| 3 * c;
    let d_lifted = |r: i64| 6 * r;
    assert!(ct_repairs(add_fn, d_lifted, -10..11, up(3), up(7)));
    assert!(!ct_repairs(add_fn, d_lifted, -10..11, up(3), up(6)));
}

/// Parity readout on Z/4 under +1: 0 ~ 2 and 1 ~ 3 at depths 0..3, and 0 is separated
/// from 1.
#[test]
fn test_der39_behavioral_quotient_finite_words_and_coarsest_comparison() {
    let action = |_c: &i64, s: &i64| (s + 1) % 4;
    let observe = |s: &i64| s % 2;
    let alphabet = [0];

    for d in 0..4 {
        assert!(bq_bounded_behavioral_eq(action, observe, &alphabet, d, &0, &2));
        assert!(bq_bounded_behavioral_eq(action, observe, &alphabet, d, &1, &3));
        assert!(!bq_bounded_behavioral_eq(action, observe, &alphabet, d, &0, &1));
    }
}

/// A 3-state system whose report-equality relation is not a congruence; its closure is a
/// congruence and is the full relation of 9 pairs.
#[test]
fn test_der40_context_reflection_closure_and_non_reflecting_countermodel() {
    let states = ["left", "middle", "right"];
    let report = |x: &str| x == "right";
    let act_fn = |_c: &&str, x: &&str| if *x == "left" { "left" } else { "right" };
    let mut base_rel: Rel<&str> = Rel::new();
    for x in states {
        for y in states {
            if report(x) == report(y) {
                base_rel.insert((x, y));
            }
        }
    }

    assert!(base_rel.contains(&("left", "middle")));
    assert!(!base_rel.contains(&("left", "right")));
    assert!(!cr_is_congruent(&base_rel, act_fn, &["u"]));

    let closure = cr_congruence_closure(&base_rel, act_fn, &states, &["u"]);
    assert!(cr_is_congruent(&closure, act_fn, &["u"]));
    assert_eq!(closure.len(), 9);
}

/// First accepted witness of a scan, the interleave keeps every canonical item within
/// twice the canonical length, and four guarded-step instances.
#[test]
fn test_der41_faithful_representation_interleave_and_guarded_reentry() {
    let witnesses = [1, 3, 5, 8, 9];
    assert_eq!(fr_scan(|x| x % 2 == 0, &witnesses), Some(8));
    assert_eq!(fr_scan(|x| *x > 10, &witnesses), None);

    let proposals = [100, 200];
    let canonical = [1, 2, 3];
    let interleaved = fr_interleave(&proposals, &canonical);
    for c in &canonical {
        assert!(interleaved.contains(c));
    }
    assert!(interleaved.len() <= 2 * canonical.len());

    assert!(fr_guarded_step("anch1", 0, 2, "anch1", 1, 2));
    assert!(fr_guarded_step("anch1", 1, 2, "anch1", 2, 2));
    assert!(!fr_guarded_step("anch1", 2, 2, "anch1", 3, 2));
    assert!(!fr_guarded_step("anch1", 0, 2, "anch2", 1, 2));
}

/// At count 0 add-then-remove runs and remove-then-add is refused; two words agree for
/// counts 1..4; an antisymmetric 1-cochain has equal totals on three related words.
#[test]
fn test_der42_guarded_history_coherence_and_local_moves() {
    let step = |s: &i64, ev: &bool| count_step(*s, *ev);
    assert_eq!(ghc_replay(step, &[true, false], 0), Some(0));
    assert_eq!(ghc_replay(step, &[false, true], 0), None);

    for c in 1..5 {
        let legal_res = ghc_replay(step, &[true, false, true, false], c);
        let swapped_res = ghc_replay(step, &[true, true, false, false], c);
        assert_eq!(legal_res, swapped_res);
    }

    let phi_map = BTreeMap::from([("e01", 3), ("e10", -3), ("e12", 4), ("e21", -4), ("e02", 7), ("e20", -7)]);
    let phi = |e: &&str| phi_map[e];
    let w_base = ["e01", "e12"];
    let w_backtrack = ["e01", "e02", "e20", "e12"];
    let w_face_replaced = ["e02"];
    assert_eq!(ghc_total_cochain(phi, &w_base), ghc_total_cochain(phi, &w_backtrack));
    assert_eq!(ghc_total_cochain(phi, &w_base), ghc_total_cochain(phi, &w_face_replaced));
}

/// Singleton cover of the two booleans: the sections are compatible, the union report
/// restricts to them, and it takes different values at the two points.
#[test]
fn test_der43_observer_descent_and_equality_constraint_countermodel() {
    let member = |i: &bool, x: &bool| i == x;
    let sections = |i: &bool, _x: &bool| *i;
    let owner = |x: &bool| *x;
    let pts = [false, true];

    assert!(od_compatible(member, sections, &pts, &pts));
    let union_fn = |x: &bool| od_union_report(owner, sections, x);
    assert!(od_restricts(member, sections, union_fn, &pts, &pts));
    assert_ne!(union_fn(&false), union_fn(&true));
}

/// Two parity observers that differ only in their context map: both satisfy the O1
/// criterion on three words; the O2 criterion holds for the forgetting context and fails
/// for the identity context.
///
/// Python: asserted that the adapter dictionary holds `None` under two keys it had just
/// been built with. That is kept, and the adapter's two derived maps are compared with
/// the model's own on the sample words.
#[test]
fn test_der44_original_genesis_observer_and_forgotten_history_context() {
    let parity = |context: Box<dyn Fn(&&'static str, &[i64]) -> Vec<i64>>| OriginalObserverModel {
        initial: false,
        update: Box::new(|_d: &i64, s: &bool| !s),
        profile: Box::new(|s: &bool| *s),
        context,
    };
    let obs_forgotten = parity(Box::new(|_c, word| if word.is_empty() { vec![0] } else { vec![] }));
    let obs_id = parity(Box::new(|_c, word| word.to_vec()));

    let sample_words: Vec<Vec<i64>> = vec![vec![], vec![0], vec![0, 0]];

    let adapted = obs_forgotten.adapt_original();
    assert!(adapted.evaluator.is_none());
    assert!(adapted.policy.is_none());
    for w in &sample_words {
        assert_eq!((adapted.history_reaccess)(w), obs_forgotten.reached(w));
        assert_eq!((adapted.presentation_report)(w), obs_forgotten.history_profile(w));
    }

    assert!(ogo_o1_criterion(&obs_forgotten, &sample_words));
    assert!(ogo_o2_criterion(&obs_forgotten, &["u"], &sample_words));
    assert!(ogo_o1_criterion(&obs_id, &sample_words));
    assert!(!ogo_o2_criterion(&obs_id, &["u"], &sample_words));
}

/// Two exhibited cuts on the booleans are valid, none is valid on a one-point carrier,
/// and the two responses tie on item cost and differ on arity cost.
#[test]
fn test_der45_primitive_admission_floor_and_arity_cost_tiebreaker() {
    let forward_rel = |x: &bool, y: &bool| !*x && *y;
    let reverse_rel = |x: &bool, y: &bool| *x && !*y;
    assert!(paf_exhibited_cut_valid(forward_rel, &false, &true, &[false, true]));
    assert!(paf_exhibited_cut_valid(reverse_rel, &true, &false, &[false, true]));
    for rel_val in [true, false] {
        assert!(!paf_exhibited_cut_valid(|_x: &i64, _y: &i64| rel_val, &0, &0, &[0]));
    }

    assert_eq!(paf_item_cost(Response::UnaryMark), paf_item_cost(Response::BinaryLink));
    assert!(paf_arity_cost(Response::UnaryMark) < paf_arity_cost(Response::BinaryLink));
}

/// Mask and plug round trip on one tuple; separation by a tuple agrees with the cover
/// predicate on four candidates.
#[test]
fn test_der46_primitive_context_floor_and_vertex_cover_equivalence() {
    let tup = [1, 3, 1, 4];
    let masked = pcf_mask(1, &tup);
    assert_eq!(masked, [None, Some(3), None, Some(4)]);
    assert_eq!(pcf_plug(1, &masked), tup);
    assert!(pcf_recognizes(&tup, 1, &masked));
    assert!(!pcf_recognizes(&tup, 2, &masked));

    assert!(!pcf_apart(&[], 0, 1));
    for (a, b) in [(0, 1), (1, 2), (0, 2)] {
        assert_eq!(pcf_apart(&[1], a, b), a == 1 || b == 1);
    }

    let reqs = [(0, 1), (1, 2), (2, 3)];
    let candidates: [&[i64]; 4] = [&[1, 2], &[0, 2], &[1], &[0, 3]];
    for candidate in candidates {
        let sep_all = reqs.iter().all(|&(a, b)| pcf_apart(candidate, a, b));
        assert_eq!(sep_all, pcf_covers(candidate, &reqs));
    }
}

/// On all 8 bit triples the decoder of the observer lands in the same repair class, and
/// no triple satisfies x0 = x1, x1 = x2, x2 != x0.
#[test]
fn test_der52_local_compatibility_binary_decoder_and_3window_frustration() {
    for bits in product(&[false, true], 3) {
        let triple = (bits[0], bits[1], bits[2]);
        let decoded = lc_binary_decoder(lc_complete_observer(triple));
        assert!(lc_repair_class(triple, decoded));
    }

    assert!(!lc_repair_class((false, false, false), (false, false, true)));

    for bits in product(&[false, true], 3) {
        assert!(!lc_three_window_global_consistent(bits[0], bits[1], bits[2]));
    }
}

/// Five small reductions carrying OWE labels: status vectors, an orientation-forgetting
/// pair defect, a period-2 and a period-4 step on bool pairs, the two-orbit weight
/// solution on three inputs, and the shortcut visibility bound for d = 0..4.
#[test]
fn test_der56_bridge_obligation_reductions_owe07_to_owe13() {
    let ctrl_vec = [Status::ControlOnly; 5];
    let disc_vec = [Status::Discharged; 5];
    assert!(bor_controls_run5(&ctrl_vec));
    assert!(!bor_end_to_end5(&ctrl_vec));
    assert!(bor_end_to_end5(&disc_vec));

    let w1 = |u: bool, v: bool| !u && v;
    let w2 = |u: bool, v: bool| u && !v;
    assert_ne!(w1(false, true), w2(false, true));
    for uv in product(&[false, true], 2) {
        assert_eq!(bor_wdp_pair_defect(w1, uv[0], uv[1]), bor_wdp_pair_defect(w2, uv[0], uv[1]));
    }

    for bs in product(&[false, true], 2) {
        let p = (bs[0], bs[1]);
        assert_eq!(bor_step4_triv(bor_step4_triv(p)), p);
        assert_ne!(bor_step4_sheet(bor_step4_sheet(p)), p);
        let p4 = bor_step4_sheet(bor_step4_sheet(bor_step4_sheet(bor_step4_sheet(p))));
        assert_eq!(p4, p);
    }

    for (c1, c2) in [(5, 8), (10, 17), (3, 4)] {
        let (w1, w2) = bor_two_orbit_weights(c1, c2);
        assert_eq!(w1 + w2, c1);
        assert_eq!(2 * w1 + w2, c2);
    }

    for d in 0..5 {
        let far_dist = 2 * d + 3;
        assert!(!bor_shortcut_repair_visible(d, far_dist, false));
        assert!(bor_shortcut_repair_visible(d, far_dist, true));
    }
}

// ---- Integration seams ----

/// Events of the cover-admission replay in seam 1: the root supply event or a token.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CoverEv {
    Supply(String),
    Tok(i64),
}

/// Seam DER-45 -> DER-46 -> DER-31 -> DER-32: one valid cut, one cover, and a cover
/// admission replay that is the same with and without the root supply event in front.
///
/// Python typed the events loosely (a string or an integer). Here a supply event with a
/// mark other than the root is refused; no such event occurs in the test.
#[test]
fn test_seam1_pre_seal_cut_to_context_cover_and_literal_root_history() {
    assert!(paf_exhibited_cut_valid(|x: &i64, y: &i64| *x == 0 && *y == 1, &0, &1, &[0, 1]));
    let reqs = [(0, 1), (1, 2)];
    assert!(pcf_covers(&[1], &reqs));

    let step_fn = |cov: &Vec<i64>, ev: &CoverEv| match ev {
        CoverEv::Supply(mark) if mark == LITERAL_ROOT => Some(cov.clone()),
        CoverEv::Supply(_) => None,
        CoverEv::Tok(t) if cov.contains(t) => None,
        CoverEv::Tok(t) => {
            let mut next = cov.clone();
            next.push(*t);
            Some(next)
        }
    };
    let (rooted_evs, res_rooted, res_plain) = gc_literal_root_replay(
        step_fn,
        |m| CoverEv::Supply(m.to_string()),
        &[CoverEv::Tok(1), CoverEv::Tok(2)],
        Vec::new(),
    );
    assert_eq!(rooted_evs, [CoverEv::Supply("<>".to_string()), CoverEv::Tok(1), CoverEv::Tok(2)]);
    assert_eq!(res_rooted, Some(vec![1, 2]));
    assert_eq!(res_rooted, res_plain);
}

/// Seam DER-34 -> DER-35 -> DER-39: on the size-4 sharp chain the depth-2 relations of
/// the three models coincide on all 16 pairs.
#[test]
fn test_seam2_moore_horizon_to_bisimulation_tolerance_and_behavioral_quotient() {
    let obs = |s: i64| fd_sharp_observe(4, s);
    let upd = |s: i64, sym: i64| fd_sharp_update(4, s, sym);
    let step_rel = |lbl: &i64, x: i64, y: i64| upd(x, *lbl) == y;
    let action = |sym: &i64, s: &i64| upd(*s, *sym);

    let r2_bisim = rr_approximation(&step_rel, &obs, 2, &[0, 1, 2, 3], &[0]);
    for s in 0..4 {
        for t in 0..4 {
            let rel_34 = fd_related(&obs, &upd, &[0], 2, s, t);
            let rel_35 = r2_bisim.contains(&(s, t));
            let rel_39 = bq_bounded_behavioral_eq(action, |s: &i64| obs(*s), &[0], 2, &s, &t);
            assert_eq!(rel_34, rel_35);
            assert_eq!(rel_35, rel_39);
        }
    }
}

/// Seam DER-40 -> DER-41 -> DER-43 -> DER-44: the congruence closure of profile equality
/// for the mod-4 counter has 8 pairs, and a scan over an interleave finds state 1.
#[test]
fn test_seam3_context_reflection_to_faithful_transport_and_genesis_observer() {
    let obs_model: OriginalObserverModel<i64, i64, i64> = OriginalObserverModel {
        initial: 0,
        update: Box::new(|d, s| (s + d) % 4),
        profile: Box::new(|s| s % 2),
        context: Box::new(|c, w| {
            let mut out = w.to_vec();
            out.push(*c);
            out
        }),
    };
    let states = [0i64, 1, 2, 3];
    let mut base_rel: Rel<i64> = Rel::new();
    for x in states {
        for y in states {
            if (obs_model.profile)(&x) == (obs_model.profile)(&y) {
                base_rel.insert((x, y));
            }
        }
    }
    let act = |c: &i64, s: &i64| (obs_model.update)(c, s);
    let closure = cr_congruence_closure(&base_rel, act, &states, &[1]);
    assert!(cr_is_congruent(&closure, act, &[1]));
    assert_eq!(closure.len(), 8);

    let hit = fr_scan(|s| (obs_model.profile)(s) == 1, &fr_interleave(&[0, 2], &[1, 3]));
    assert_eq!(hit, Some(1));
}

/// Seam DER-37 -> DER-47 -> DER-53: an exact 1-cochain on K4 has zero d1; its edge table
/// pushed through one identification and root-normalized has a zero root column.
#[test]
fn test_seam4_source25_pair_push_to_tree_gauge_and_cochain_exactness() {
    let vertices = [0, 1, 2, 3];
    let q = |v: i64| s25_identification_map(1, 2, v);
    let phi = Cochain0::new(2, 5, 5, 9);
    let w1 = k4_d0(phi);
    assert_eq!(k4_d1(w1), Cochain2::ZERO);

    let edge_table: Table = BTreeMap::from([((0, 1), w1.e01), ((0, 2), w1.e02), ((1, 2), w1.e12), ((2, 3), w1.e23)]);
    let table_fn = |x: i64, y: i64| table_get(&edge_table, x, y);
    let mut pushed = Table::new();
    for i in 0..3 {
        for j in 0..3 {
            pushed.insert((i, j), s25_matrix_push(&vertices, &q, &table_fn, i, j));
        }
    }
    let norm_pushed = tree_normal_table(0, &pushed, &[0, 1, 2]);
    for x in [0, 1, 2] {
        assert_eq!(norm_pushed[&(x, 0)], 0);
    }
}

// The two `owe12` tests in this file use `checks_g03::owe12`: `Ev`, `RepWorld`, `FullWorld`,
// `compute_compensated_budget`, `replay_represented_world`, `replay_full_wdp_world`,
// `proj_to_represented_world`, and the guards `sep_b`, `aug_ok_b`, `req_ok_b`, `increase_b`.

/// Seam DER-56 -> OWE-12: with costs built from the two-orbit weights of (3, 5), the
/// compensated budget of one staged trace exceeds the nominal 3, and the full replay
/// projects to the represented replay.
#[cfg(feature = "owe12")]
#[test]
fn test_seam5_bridge_reductions_to_owe12_positive_cost_replay() {
    use checks_g03::owe12::{
        compute_compensated_budget, proj_to_represented_world, replay_full_wdp_world, replay_represented_world, Ev,
        FullWorld, RepWorld,
    };

    let (w1, w2) = bor_two_orbit_weights(3, 5); // w1 = 2, w2 = 1
    let costs = (w2, w1, w1 + w2, 1);
    let trace = vec![Ev::AdmitTok(0), Ev::AdmitTok(1), Ev::AdmitTok(2), Ev::Require(0, 1), Ev::AddView(vec![0])];
    let b_comp = compute_compensated_budget(3, costs, &trace, None);
    assert!(b_comp > 3);

    let w0_rep = RepWorld::empty(3);
    let w0_full = FullWorld::empty(b_comp);
    let final_rep = replay_represented_world(&trace, &w0_rep);
    let final_full = replay_full_wdp_world(costs, &trace, &w0_full);
    assert_eq!(proj_to_represented_world(&final_full), final_rep);
}

// ---- End-to-end pipeline ----

/// One instance from each of five stages, run in sequence: a valid cut and a cover; the
/// size-5 chain separates 0 from 1 at depth 3; d1 d0 and d3 d2 vanish on one cochain
/// each; the exact Trotter response matrix at M = 1, r = 1/10 has dimension 8, three zero
/// modes and staggered Rayleigh quotient -1/706440; one guarded schedule ends at 2.
/// The stages share no data; "pipeline" names the order only.
///
/// Python: stage 1 also asserted the constant `LITERAL_ROOT == "<>"`; dropped. The
/// docstring listed OWE-12 and DER-75 stages that the body never ran.
#[test]
fn test_e2e_pipeline_from_literal_root_to_trotter_and_terminal_capstone() {
    // Stage 1
    assert!(paf_exhibited_cut_valid(|x: &i64, y: &i64| x < y, &0, &1, &[0, 1]));
    assert!(pcf_covers(&[0, 1], &[(0, 1), (1, 2)]));

    // Stage 2
    let obs = |s: i64| fd_sharp_observe(5, s);
    let upd = |s: i64, sym: i64| fd_sharp_update(5, s, sym);
    assert!(!fd_related(&obs, &upd, &[0], 3, 0, 1));

    // Stage 3
    let phi = Cochain0::new(1, 4, -2, 7);
    assert_eq!(k4_bianchi_cycle_sum(k4_d1(k4_d0(phi))), 0);
    let fc = PentCochain2::from_arr([2, -1, 3, 0, 4, -2, 1, 5, -3, 2]);
    assert_eq!(pent_d3(pent_d2(fc)), 0);

    // Stage 4
    let res_m1 = trotter::compute_exact_response_matrix(1, &trotter::q(1, 10)).unwrap();
    assert_eq!(res_m1.dim_g, 8);
    assert_eq!(res_m1.zero_modes, 3);
    assert_eq!(res_m1.rayleigh_stag, trotter::q(-1, 706440));

    // Stage 5
    assert_eq!(run_guarded_schedule(2, &[false, true, false, true]), Some(2));
}

// ============================================================================
// SECTION 3: hand-written operator mutants and their oracles
// ============================================================================

fn check_eq<T: PartialEq + Debug>(got: T, want: T) -> Result<(), String> {
    if got == want {
        Ok(())
    } else {
        Err(format!("got {got:?}, want {want:?}"))
    }
}

/// The oracle must accept the original and reject the mutant.
fn assert_mutant_killed(name: &str, original: Result<(), String>, mutant: Result<(), String>) {
    if let Err(e) = original {
        panic!("oracle rejects the unmutated {name}: {e}");
    }
    assert!(mutant.is_err(), "mutant of {name} survived");
}

/// 18 mutants of the section-1 models, one per Python entry and in the same order. Each
/// comment gives the Python flip and the operator it lands on.
#[test]
fn test_ast_mutations_vuln02_layer6_domain_functions_killed() {
    // 1. k4_d0, Sub -> Add: first Sub is in e01 (`phi.p1 - phi.p0`).
    let oracle = |f: &dyn Fn(Cochain0) -> Cochain1| check_eq(k4_d1(f(Cochain0::new(1, 3, 5, 7))), Cochain2::ZERO);
    let mutant = |phi: Cochain0| Cochain1 { e01: phi.p1 + phi.p0, ..k4_d0(phi) };
    assert_mutant_killed("k4_d0", oracle(&k4_d0), oracle(&mutant));

    // 2. k4_d1, Add -> Sub: f012 is `(e01 + e12) - e02`; the inner Add is reached first.
    let oracle = |f: &dyn Fn(Cochain1) -> Cochain2| check_eq(f(k4_d0(Cochain0::new(1, 3, 5, 7))), Cochain2::ZERO);
    let mutant = |w: Cochain1| Cochain2 { f012: w.e01 - w.e12 - w.e02, ..k4_d1(w) };
    assert_mutant_killed("k4_d1", oracle(&k4_d1), oracle(&mutant));

    // 3. k4_bianchi_cycle_sum, Sub -> Add: `((f012 - f013) + f023) - f123`; innermost Sub.
    let oracle = |f: &dyn Fn(Cochain2) -> i64| check_eq(f(k4_d1(Cochain1::from_arr([1, 2, 3, 4, 5, 6]))), 0);
    let mutant = |f: Cochain2| f.f012 + f.f013 + f.f023 - f.f123;
    assert_mutant_killed("k4_bianchi_cycle_sum", oracle(&k4_bianchi_cycle_sum), oracle(&mutant));

    // 4. classify_diag, Eq -> NotEq: first comparison is `phi == 0`.
    let oracle = |f: &dyn Fn(i64, i64) -> Diag| check_eq(f(0, 5), Diag::Exact);
    let mutant = |phi: i64, gamma: i64| {
        if phi != 0 {
            Diag::Exact
        } else if gamma == 0 {
            Diag::ClosedResidual
        } else {
            Diag::ActiveClosureFailure
        }
    };
    assert_mutant_killed("classify_diag", oracle(&classify_diag), oracle(&mutant));

    // 5. pent_d3, Sub -> Add: innermost Sub is `t1234 - t0234`.
    let oracle =
        |f: &dyn Fn(PentCochain3) -> i64| check_eq(f(pent_d2(PentCochain2::from_arr([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]))), 0);
    let mutant = |g: PentCochain3| g.t1234 + g.t0234 + g.t0134 - g.t0124 + g.t0123;
    assert_mutant_killed("pent_d3", oracle(&pent_d3), oracle(&mutant));

    // 6. count_step, Add -> Sub: the only Add is `supply + 1` in the finish branch.
    let oracle = |f: &dyn Fn(i64, bool) -> Option<i64>| check_eq(f(2, true), Some(3));
    let mutant = |supply: i64, event: bool| if event { Some(supply - 1) } else { count_step(supply, event) };
    assert_mutant_killed("count_step", oracle(&count_step), oracle(&mutant));

    // 7. tree_potential, Eq -> NotEq: the only comparison is `x == root`.
    let table: Table = BTreeMap::from([((0, 0), 9), ((1, 0), 4)]);
    let oracle = |f: &dyn Fn(i64, &Table, i64) -> i64| check_eq(f(0, &table, 0), 0);
    let mutant = |root: i64, tab: &Table, x: i64| if x != root { 0 } else { table_get(tab, x, root) };
    assert_mutant_killed("tree_potential", oracle(&tree_potential), oracle(&mutant));

    // 8. geometric_sum, Pow -> Mult: `d ** j` becomes `d * j`.
    let oracle = |f: &dyn Fn(i64, u32) -> i64| check_eq(f(3, 3), 1 + 3 + 9);
    let mutant = |d: i64, r: u32| (0..r).map(|j| d * i64::from(j)).sum::<i64>();
    assert_mutant_killed("geometric_sum", oracle(&geometric_sum), oracle(&mutant));

    // 9. tri_d0_map, Sub -> Add: first Sub is in e01 (`f1 - f0`).
    let oracle = |f: &dyn Fn(i64, i64, i64) -> TriEdges| check_eq(tri_d1_map(f(2, 5, 9)), 0);
    let mutant = |f0: i64, f1: i64, f2: i64| TriEdges { e01: f1 + f0, ..tri_d0_map(f0, f1, f2) };
    assert_mutant_killed("tri_d0_map", oracle(&tri_d0_map), oracle(&mutant));

    // 10. tri_d1_map, Sub -> Add: the only Sub is the outer one, before e02.
    let oracle = |f: &dyn Fn(TriEdges) -> i64| check_eq(f(tri_d0_map(2, 5, 9)), 0);
    let mutant = |x: TriEdges| x.e01 + x.e12 + x.e02;
    assert_mutant_killed("tri_d1_map", oracle(&tri_d1_map), oracle(&mutant));

    // 11. ghc_vertex_boundary, Sub -> Add: the Sub between the two indicators.
    let oracle = |f: &dyn Fn(&[(i64, i64)], i64) -> i64| check_eq(f(&[(0, 1), (1, 2)], 1), 0);
    let mutant = |edges: &[(i64, i64)], vertex: i64| {
        edges.iter().map(|&(src, dst)| i64::from(vertex == dst) + i64::from(vertex == src)).sum::<i64>()
    };
    assert_mutant_killed("ghc_vertex_boundary", oracle(&ghc_vertex_boundary), oracle(&mutant));

    // 12. fd_sharp_update, Add -> Sub: `state + 1` inside the min.
    let oracle = |f: &dyn Fn(i64, i64, i64) -> i64| check_eq(f(5, 1, 0), 2);
    let mutant = |size: i64, state: i64, symbol: i64| if symbol == 0 { (state - 1).min(size - 1) } else { state };
    assert_mutant_killed("fd_sharp_update", oracle(&fd_sharp_update), oracle(&mutant));

    // 13. s25_incidence, Eq -> NotEq: `q(source) == target`.
    let ident = |v: i64| v;
    let oracle = |f: &dyn Fn(&dyn Fn(i64) -> i64, i64, i64) -> i64| check_eq(f(&ident, 2, 2), 1);
    let mutant = |q: &dyn Fn(i64) -> i64, target: i64, source: i64| i64::from(q(source) != target);
    assert_mutant_killed("s25_incidence", oracle(&s25_incidence), oracle(&mutant));

    // 14. pcf_apart, Or -> And: the only boolean operator, in the return line.
    let oracle = |f: &dyn Fn(&[i64], i64, i64) -> bool| check_eq(f(&[1], 1, 2), true);
    let mutant = |tup: &[i64], a: i64, b: i64| a != b && (tup.contains(&a) && tup.contains(&b));
    assert_mutant_killed("pcf_apart", oracle(&pcf_apart), oracle(&mutant));

    // 15. lc_repair_class, BitXor -> BitAnd: first xor is `x[0] ^ x[1]`.
    let oracle = |f: &dyn Fn(Bits3, Bits3) -> bool| check_eq(f((true, false, false), (true, false, false)), true);
    let mutant = |x: Bits3, y: Bits3| (x.2 == y.2) && ((x.0 & x.1) == (y.0 ^ y.1));
    assert_mutant_killed("lc_repair_class", oracle(&lc_repair_class), oracle(&mutant));

    // 16. bor_two_orbit_weights, Sub -> Add: first Sub is `c2 - c1`.
    let oracle = |f: &dyn Fn(i64, i64) -> (i64, i64)| check_eq(f(3, 5), (2, 1));
    let mutant = |c1: i64, c2: i64| (c2 + c1, 2 * c1 - c2);
    assert_mutant_killed("bor_two_orbit_weights", oracle(&bor_two_orbit_weights), oracle(&mutant));

    // 17. bor_shortcut_repair_visible, Add -> Sub: `2 * d + 2`.
    let oracle = |f: &dyn Fn(i64, i64, bool) -> bool| check_eq(f(0, 2, false), true);
    let mutant = |d: i64, dist: i64, rewired: bool| (if rewired { 1 } else { dist }) <= 2 * d - 2;
    assert_mutant_killed("bor_shortcut_repair_visible", oracle(&bor_shortcut_repair_visible), oracle(&mutant));

    // 18. fr_guarded_step, And -> Or: one four-way conjunction, all four joins flip.
    let oracle = |f: &dyn Fn(&str, i64, i64, &str, i64, i64) -> bool| check_eq(f("a", 0, 2, "b", 1, 2), false);
    let mutant = |anchor_a: &str, spent_a: i64, ceiling_a: i64, anchor_b: &str, spent_b: i64, ceiling_b: i64| {
        anchor_b == anchor_a || ceiling_b == ceiling_a || spent_b == spent_a + 1 || spent_b <= ceiling_b
    };
    assert_mutant_killed("fr_guarded_step", oracle(&fr_guarded_step), oracle(&mutant));
}

/// 4 mutants of the Trotter calculator. The originals are the functions of
/// `checks_g02::trotter`; each mutant is a local copy with one operator flipped.
#[test]
fn test_ast_mutations_vuln03_trotter_calculator_killed() {
    use trotter::{q, qi};
    let r = q(1, 10);
    let pw = |x: &Q, k: usize| num_traits::pow(x.clone(), k);

    // 1. closed_form_lambda_stag_m1, Div -> Mult: the only Div is in the return line,
    //    `-(r ** 4) / den`.
    let oracle = |f: &dyn Fn(&Q) -> Result<Q, String>| check_eq(f(&r), Ok(q(-1, 706440)));
    let mutant = |r: &Q| -> Result<Q, String> {
        let quad = r * r + qi(4) * r + qi(8);
        if *r == qi(-2) || quad.is_zero() {
            return Err("singular rational expression".into());
        }
        let den = qi(4) * (r + qi(2)) * quad;
        Ok(-pw(r, 4) * den)
    };
    assert_mutant_killed("closed_form_lambda_stag_m1", oracle(&trotter::closed_form_lambda_stag_m1), oracle(&mutant));

    // 2. closed_form_lambda_stag_m2, Add -> Sub: in the numerator factor
    //    `((r**3 + 8 r**2) + 32 r) + 32` the innermost Add is reached first.
    let oracle = |f: &dyn Fn(&Q) -> Result<Q, String>| check_eq(f(&r), Ok(q(-35281, 90644998440)));
    let mutant = |r: &Q| -> Result<Q, String> {
        let num = pw(r, 4) * (pw(r, 3) - qi(8) * pw(r, 2) + qi(32) * r + qi(32));
        let den = qi(4)
            * (pw(r, 6)
                + qi(16) * pw(r, 5)
                + qi(128) * pw(r, 4)
                + qi(512) * pw(r, 3)
                + qi(1280) * pw(r, 2)
                + qi(2048) * r
                + qi(2048));
        if den.is_zero() {
            return Err("singular rational expression".into());
        }
        Ok(-num / den)
    };
    assert_mutant_killed("closed_form_lambda_stag_m2", oracle(&trotter::closed_form_lambda_stag_m2), oracle(&mutant));

    // 3. matrix_nullity, Sub -> Add: `len(A[0]) - matrix_rank(A)`.
    let identity = trotter::mat_eye(2);
    let oracle = |f: &dyn Fn(&trotter::Mat) -> usize| check_eq(f(&identity), 0);
    let mutant = |a: &trotter::Mat| a[0].len() + trotter::matrix_rank(a);
    assert_mutant_killed("matrix_nullity", oracle(&trotter::matrix_nullity), oracle(&mutant));

    // 4. evaluate_polynomial, Add -> Sub: the Horner step `val * x + c`.
    let coeffs = [qi(1), qi(2), qi(3)];
    let oracle = |f: &dyn Fn(&[Q], &Q) -> Q| check_eq(f(&coeffs, &qi(1)), qi(6));
    let mutant = |coeffs: &[Q], x: &Q| coeffs.iter().fold(Q::zero(), |acc, c| acc * x - c);
    assert_mutant_killed("evaluate_polynomial", oracle(&trotter::evaluate_polynomial), oracle(&mutant));
}

/// 5 mutants of the OWE-12 replay model (see the NOTE above `test_seam5...`).
///
/// Mutants 4 and 5 are expressed through the public replay API instead of copying the
/// replay internals:
/// - 4: the compensated budget is affine in the cost tuple, so the event counts
///   (nSup, nAdm, nRet, nEv) are read off the original function with unit cost tuples
///   and the mutated final formula is applied to them.
/// - 5: the original add-view step is run through `replay_represented_world` on a
///   one-event trace; the mutant copies its result and, when the step was taken, sets
///   the budget to `budget + 1` in place of `budget - 1`.
#[cfg(feature = "owe12")]
#[test]
fn test_ast_mutations_owe12_positive_cost_replay_bridge_killed() {
    use checks_g03::owe12::{
        aug_ok_b, compute_compensated_budget, increase_b, replay_represented_world, req_ok_b, sep_b, Ev, RepWorld,
    };

    // 1. sep_b, NotEq -> Eq: the outer comparison `(i in col) != (j in col)`.
    let oracle = |f: &dyn Fn(&[usize], usize, usize) -> bool| check_eq(f(&[0], 0, 1), true);
    let mutant = |col: &[usize], i: usize, j: usize| col.contains(&i) == col.contains(&j);
    assert_mutant_killed("sep_b", oracle(&sep_b), oracle(&mutant));

    // 2. aug_ok_b, And -> Or: one three-way conjunction, both joins flip.
    let oracle = |f: &dyn Fn(usize, &[Vec<usize>], &[usize]) -> bool| check_eq(f(1, &[], &[0]), false);
    let mutant = |data_len: usize, views: &[Vec<usize>], col: &[usize]| {
        col.iter().all(|&p| p < data_len) || !views.contains(&col.to_vec()) || increase_b(data_len, views, col)
    };
    assert_mutant_killed("aug_ok_b", oracle(&aug_ok_b), oracle(&mutant));

    // 3. req_ok_b, NotEq -> Eq: the first comparison `i != j`.
    let oracle = |f: &dyn Fn(usize, &[(usize, usize)], usize, usize) -> bool| check_eq(f(3, &[], 1, 1), false);
    let mutant = |data_len: usize, reqs: &[(usize, usize)], i: usize, j: usize| {
        (i == j) && (i < data_len) && (j < data_len) && !reqs.contains(&(i, j))
    };
    assert_mutant_killed("req_ok_b", oracle(&req_ok_b), oracle(&mutant));

    // 4. compute_compensated_budget, Add -> Sub: the loop has no binary Add (its counters
    //    use augmented assignment), so the first Add is the inner one of
    //    `(c_sup * n_sup + c_adm * n_adm) + c_ret * n_ret`.
    let trace = vec![Ev::AdmitTok(0), Ev::AdmitTok(1), Ev::Require(0, 1)];
    let original = |b0: i64, costs: (i64, i64, i64, i64), tr: &[Ev]| compute_compensated_budget(b0, costs, tr, None);
    let mutant = |b0: i64, costs: (i64, i64, i64, i64), tr: &[Ev]| {
        let n_sup = compute_compensated_budget(b0, (1, 0, 0, 1), tr, None) - b0;
        let n_adm = compute_compensated_budget(b0, (0, 1, 0, 1), tr, None) - b0;
        let n_ret = compute_compensated_budget(b0, (0, 0, 1, 1), tr, None) - b0;
        let n_ev = compute_compensated_budget(b0, (0, 0, 0, 2), tr, None) - b0;
        let (c_sup, c_adm, c_ret, c_ev) = costs;
        b0 + (c_sup * n_sup - c_adm * n_adm + c_ret * n_ret) + (c_ev - 1) * n_ev
    };
    let oracle = |f: &dyn Fn(i64, (i64, i64, i64, i64), &[Ev]) -> i64| check_eq(f(3, (2, 3, 4, 1), &trace), 17);
    assert_mutant_killed("compute_compensated_budget", oracle(&original), oracle(&mutant));

    // 5. step_represented_add_view, Sub -> Add: `budget - 1` in the taken branch.
    let w = RepWorld {
        data: vec![0, 1],
        views: vec![],
        reqs: vec![],
        refusals: vec![],
        budget: 3,
        aug_licensed: true,
        notes: vec![],
    };
    let original = |w: &RepWorld, col: &[usize]| replay_represented_world(&[Ev::AddView(col.to_vec())], w);
    let mutant = |w: &RepWorld, col: &[usize]| {
        let mut out = original(w, col);
        if out.views.len() > w.views.len() {
            out.budget = w.budget + 1;
        }
        out
    };
    let oracle = |f: &dyn Fn(&RepWorld, &[usize]) -> RepWorld| check_eq(f(&w, &[0]).budget, 2);
    assert_mutant_killed("step_represented_add_view", oracle(&original), oracle(&mutant));
}

// ============================================================================
// Claim hygiene
// ============================================================================

/// Lower-cased word tokens (runs of letters, digits and underscore) with byte offsets.
fn word_tokens(text: &str) -> Vec<(usize, usize, String)> {
    let mut out = Vec::new();
    let mut start: Option<usize> = None;
    for (idx, ch) in text.char_indices() {
        let is_word = ch.is_alphanumeric() || ch == '_';
        match (is_word, start) {
            (true, None) => start = Some(idx),
            (false, Some(s)) => {
                out.push((s, idx, text[s..idx].to_lowercase()));
                start = None;
            }
            _ => {}
        }
    }
    if let Some(s) = start {
        out.push((s, text.len(), text[s..].to_lowercase()));
    }
    out
}

/// This source file contains none of the listed overclaiming words as whole words
/// (case-insensitive), and neither of the two listed two-word phrases.
///
/// Python scanned its own source minus the pattern table. The word list here is built
/// from fragments, so the whole Rust file is scanned with nothing cut out.
#[test]
fn test_source_code_claim_hygiene() {
    let content = include_str!("test_wdp_layer6_suites.rs");

    let stems: [(&str, &[&str]); 15] = [
        ("pro", &["ves", "ve", "ved", "ving"]),
        ("guarant", &["ees", "ee", "eed"]),
        ("fundament", &["ally"]),
        ("imposs", &["ible"]),
        ("univers", &["al"]),
        ("flaw", &["less"]),
        ("perfect", &["ly"]),
        ("clear", &["ly"]),
        ("obvious", &["ly"]),
        ("simp", &["ly"]),
        ("mere", &["ly"]),
        ("weapon", &["ized"]),
        ("meta", &["physics"]),
        ("onto", &["logy"]),
        ("philosoph", &["y", "ical"]),
    ];
    let forbidden: BTreeSet<String> =
        stems.iter().flat_map(|(stem, ends)| ends.iter().map(move |end| format!("{stem}{end}"))).collect();
    assert_eq!(forbidden.len(), 21);
    let phrases = [(["mathema", "tically"].concat(), "verifies".to_string()), ("true".to_string(), ["intel", "ligence"].concat())];

    let tokens = word_tokens(content);
    assert!(tokens.len() > 1000, "the scan must see this file");
    let mut found: Vec<String> = tokens.iter().filter(|t| forbidden.contains(&t.2)).map(|t| t.2.clone()).collect();
    for pair in tokens.windows(2) {
        let gap = &content[pair[0].1..pair[1].0];
        let only_space = !gap.is_empty() && gap.chars().all(char::is_whitespace);
        if only_space && phrases.iter().any(|(a, b)| *a == pair[0].2 && *b == pair[1].2) {
            found.push(format!("{} {}", pair[0].2, pair[1].2));
        }
    }
    assert!(found.is_empty(), "forbidden words found in source: {found:?}");
}
