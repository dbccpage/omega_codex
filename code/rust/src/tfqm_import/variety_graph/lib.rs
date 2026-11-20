//! Exact enumeration of the graph model of Barbour and Smolin.
//!
//! Source: J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological
//! quantum theory", arXiv:hep-th/9203041 v1 (17 March 1992), Sec. 4 and eq. 5 (version read:
//! v1). Repository records: TFQ-2639 (source record) and TFQ-2640 (the finite statement,
//! DAG node VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC).
//!
//! A graph on n labelled points (2 <= n <= `MAX_POINTS`) is a bit mask over the n(n-1)/2
//! unordered pairs, pair (a, b) with a < b having the index given by `itertools.combinations`
//! order (0,1), (0,2), ..., (0,n-1), (1,2), .... Everything is an integer or an exact
//! rational; no floating point is used anywhere.
//!
//! Layout of the checks: the Leibnizian test (`is_leibnizian`, built from `indifference`)
//! and the automorphism count (`automorphism_count`) are separate routines that share
//! only the adjacency table. `census` evaluates both on every connected labelled graph
//! and records every disagreement; nothing is skipped on the strength of the equivalence.
//!
//! Bounds: a `Graph` can only be built by a validating constructor, so its `n` satisfies
//! 2 <= n <= `MAX_POINTS` and every row is a symmetric, irreflexive bit set below bit n.
//! Every internal index is a point number below n or a position below n, hence below
//! `MAX_POINTS`, the length of the fixed arrays; public functions that take point numbers
//! or bit sets check them and return `GraphError` instead of panicking.
//!
//! Resource limits: `automorphism_count` visits at most n! leaves (the complete graph is the
//! worst case) and `canonical_form` at most the product of the factorials of the sizes of the
//! colour classes (at most n!); both are at most 11! = 39,916,800 for one graph. `census`
//! evaluates 2^(n(n-1)/2) graphs and refuses n above 8 (2^28 graphs) unless the caller gives
//! an explicit allowance (`census_with_allowance`).
//!
//! Reports: `render_leibniz_report` and `render_census_report` produce the text of the N <= 6
//! output of the independent Python check and of the N = 7 census. Their expected texts are
//! `dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt` and `n7_output.txt`.

use num_bigint::BigInt;
use num_rational::BigRational;
use std::collections::{BTreeMap, HashMap};

/// Largest number of points supported (adjacency rows are `u32`, pair masks are `u64`:
/// 11 points have 55 pairs).
pub const MAX_POINTS: usize = 11;

/// Default allowance of labelled graphs for `census`: 2^28, the number for n = 8.
pub const DEFAULT_MASK_ALLOWANCE: u64 = 1 << 28;

/// Reasons a public call is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GraphError {
    /// Fewer than two points (n = 1 is not a model of the paper: no pair of points).
    TooFewPoints(usize),
    /// More than `MAX_POINTS` points.
    TooManyPoints(usize),
    /// A point number is not below n.
    PointOutOfRange { point: usize, n: usize },
    /// A bit set contains bits at or above n, or lacks its marked point.
    BadPointSet,
    /// An edge mask has bits beyond the n(n-1)/2 pairs.
    MaskTooLarge,
    /// The adjacency rows are not symmetric, or contain a loop, or have the wrong length.
    BadAdjacency,
    /// K_ij asked for i = j.
    SamePoint,
    /// A relabelling is not a permutation of 0..n.
    NotAPermutation,
    /// A worker thread panicked.
    WorkerFailed,
    /// A worker thread could not be started.
    SpawnFailed,
    /// The census would evaluate more labelled graphs than the allowance.
    TooLarge { n: usize, masks: u64, allowance: u64 },
    /// One canonical form arrived with two different varieties (a canonical form or
    /// variety computation is wrong).
    ClassConflict,
    /// A graph found Leibnizian has no variety (cannot happen if the code is consistent).
    VarietyMissing,
    /// `render_leibniz_report` was asked for N outside 2..=6, where the Python check has
    /// expected values.
    ReportRange(usize),
    /// Integer overflow in a pair-count computation.
    Overflow,
}

impl std::fmt::Display for GraphError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for GraphError {}

#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mutant {
    None,
    MarkNotFixed,
    RMin,
    RadiusOffByOne,
    AutSkipsLastPair,
    CanonNoBranching,
    MergeKeepsFirstMax,
    ConnIgnoresLastPoint,
    DegreeWrongSet,
    RLowerOnly,
    ColoursFirstAppearance,
    CensusTautology,
    TallyOverwrite,
}

#[cfg(test)]
thread_local! {
    static MUTANT: std::cell::Cell<Mutant> = const { std::cell::Cell::new(Mutant::None) };
}

/// Test-only switch: is mutant `x` active on this thread? Always false outside tests.
#[cfg(test)]
fn mu(x: Mutant) -> bool {
    MUTANT.with(|c| c.get() == x)
}

#[cfg(not(test))]
macro_rules! mutant {
    ($x:ident) => {
        false
    };
}

#[cfg(test)]
macro_rules! mutant {
    ($x:ident) => {
        mu(Mutant::$x)
    };
}

fn check_n(n: usize) -> Result<(), GraphError> {
    if n < 2 {
        Err(GraphError::TooFewPoints(n))
    } else if n > MAX_POINTS {
        Err(GraphError::TooManyPoints(n))
    } else {
        Ok(())
    }
}

/// A graph on `n` labelled points, rows of the adjacency table as bit sets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    n: usize,
    adj: [u32; MAX_POINTS],
}

impl Graph {
    /// Validating constructor from adjacency rows: `rows.len() == n`, no bit at or above n,
    /// no loops, symmetric.
    pub fn new(n: usize, rows: &[u32]) -> Result<Graph, GraphError> {
        check_n(n)?;
        if rows.len() != n {
            return Err(GraphError::BadAdjacency);
        }
        let full = (1u32 << n) - 1;
        let mut adj = [0u32; MAX_POINTS];
        for (a, &r) in rows.iter().enumerate() {
            if r & !full != 0 || r >> a & 1 == 1 {
                return Err(GraphError::BadAdjacency);
            }
            adj[a] = r;
        }
        for a in 0..n {
            for b in 0..n {
                if (adj[a] >> b & 1) != (adj[b] >> a & 1) {
                    return Err(GraphError::BadAdjacency);
                }
            }
        }
        Ok(Graph { n, adj })
    }

    /// The labelled graph with edge set `mask` on `n` points.
    ///
    /// Barbour-Smolin Sec. 4: a graph on N points; TFQ-2640 Statement: "the graphs on N points
    /// form a set of 2^(N(N-1)/2) elements".
    pub fn from_mask(n: usize, mask: u64) -> Result<Graph, GraphError> {
        check_n(n)?;
        let pairs = pair_count(n).ok_or(GraphError::Overflow)?;
        if pairs >= 64 || mask >> pairs != 0 {
            return Err(GraphError::MaskTooLarge);
        }
        let mut adj = [0u32; MAX_POINTS];
        let mut bit = 0;
        for a in 0..n {
            for b in (a + 1)..n {
                if mask >> bit & 1 == 1 {
                    adj[a] |= 1 << b;
                    adj[b] |= 1 << a;
                }
                bit += 1;
            }
        }
        Ok(Graph { n, adj })
    }

    /// Number of points.
    pub fn n(&self) -> usize {
        self.n
    }

    /// Row of the adjacency table of point `a` as a bit set.
    pub fn row(&self, a: usize) -> Result<u32, GraphError> {
        self.adj
            .get(a)
            .copied()
            .filter(|_| a < self.n)
            .ok_or(GraphError::PointOutOfRange { point: a, n: self.n })
    }

    fn check_point(&self, a: usize) -> Result<(), GraphError> {
        if a < self.n {
            Ok(())
        } else {
            Err(GraphError::PointOutOfRange { point: a, n: self.n })
        }
    }
}

/// Number of unordered pairs of `n` points, the number of bits of a graph mask; `None` for
/// n = 0 or on overflow.
pub fn pair_count(n: usize) -> Option<usize> {
    n.checked_sub(1).and_then(|m| n.checked_mul(m)).map(|x| x / 2)
}

/// Index of the pair (a, b) in the mask, the order of `itertools.combinations(range(n), 2)`;
/// `None` unless a < b < n (and on overflow).
pub fn pair_index(n: usize, a: usize, b: usize) -> Option<usize> {
    if a < b && b < n {
        let first = a.checked_mul(n)?;
        let skipped = a.checked_mul(a.checked_add(1)?)? / 2;
        first.checked_sub(skipped)?.checked_add(b - a - 1)
    } else {
        None
    }
}

/// The edge mask of the graph with its points renamed: point `order[p]` becomes point `p`.
/// `order` must be a permutation of 0..n.
pub fn mask_of_relabelled(g: &Graph, order: &[usize]) -> Result<u64, GraphError> {
    let n = g.n;
    let mut seen = 0u32;
    for &o in order {
        if o >= n || seen >> o & 1 == 1 {
            return Err(GraphError::NotAPermutation);
        }
        seen |= 1 << o;
    }
    if order.len() != n {
        return Err(GraphError::NotAPermutation);
    }
    Ok(relabelled_mask(g, order))
}

fn relabelled_mask(g: &Graph, order: &[usize]) -> u64 {
    let n = g.n;
    let mut mask = 0u64;
    let mut bit = 0;
    for a in 0..n {
        for b in (a + 1)..n {
            if g.adj[order[a]] >> order[b] & 1 == 1 {
                mask |= 1 << bit;
            }
            bit += 1;
        }
    }
    mask
}

fn bits(mut set: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == 0 {
            None
        } else {
            let b = set.trailing_zeros() as usize;
            set &= set - 1;
            Some(b)
        }
    })
}

/// Graph distances from `s` by breadth-first search; `None` for unreachable points.
///
/// Barbour-Smolin Sec. 4 (steps between points); TFQ-2640 Statement ("within m steps").
pub fn distances(g: &Graph, s: usize) -> Result<Vec<Option<usize>>, GraphError> {
    g.check_point(s)?;
    let mut dist = vec![None; g.n];
    dist[s] = Some(0);
    let mut frontier = vec![s];
    let mut d = 0;
    while !frontier.is_empty() {
        d += 1;
        let mut next = Vec::new();
        for &u in &frontier {
            for v in bits(g.adj[u]) {
                if dist[v].is_none() {
                    dist[v] = Some(d);
                    next.push(v);
                }
            }
        }
        frontier = next;
    }
    Ok(dist)
}

/// Is the graph connected? (TFQ-2640: the model is a connected graph; the Python check
/// tests that point 0 reaches all n points.) Uses a bit-set reachability closure.
pub fn is_connected(g: &Graph) -> bool {
    let full = (1u32 << g.n) - 1;
    let target = if mutant!(ConnIgnoresLastPoint) {
        full >> 1
    } else {
        full
    };
    within(g, 0, g.n) & target == target
}

fn within(g: &Graph, i: usize, m: usize) -> u32 {
    let mut b = 1u32 << i;
    for _ in 0..m {
        let mut nb = b;
        for v in bits(b) {
            nb |= g.adj[v];
        }
        if nb == b {
            break;
        }
        b = nb;
    }
    b
}

/// The point set of the m-th neighbourhood of `i`: all points within m steps of `i`,
/// as a bit set. Barbour-Smolin Sec. 4; TFQ-2640 Statement ("the graph induced on the
/// points within m steps of i, with i marked"). The induced graph is `g` restricted to
/// this set. A radius beyond n - 1 is clamped to n - 1: in a graph on n points the set stops
/// growing after at most n - 1 steps, so the clamp does not change the result.
pub fn within_radius(g: &Graph, i: usize, m: usize) -> Result<u32, GraphError> {
    g.check_point(i)?;
    Ok(within(g, i, m.min(g.n - 1)))
}

#[allow(clippy::too_many_arguments)]
fn marked_iso_rec(
    g: &Graph,
    order: &[usize],
    vj: u32,
    idx: usize,
    map: &mut [usize; MAX_POINTS],
    used: u32,
    j: usize,
    vi: u32,
) -> bool {
    if idx == order.len() {
        return true;
    }
    let a = order[idx];
    let cands = if idx == 0 && !mutant!(MarkNotFixed) {
        1u32 << j
    } else {
        vj & !used
    };
    let deg_a = (g.adj[a] & if mutant!(DegreeWrongSet) { vj } else { vi }).count_ones();
    for c in bits(cands) {
        if (g.adj[c] & vj).count_ones() != deg_a {
            continue;
        }
        let ok = (0..idx).all(|k| (g.adj[a] >> order[k] & 1) == (g.adj[c] >> map[k] & 1));
        if ok {
            map[idx] = c;
            if marked_iso_rec(g, order, vj, idx + 1, map, used | 1 << c, j, vi) {
                return true;
            }
        }
    }
    false
}

fn marked_iso(g: &Graph, vi: u32, i: usize, vj: u32, j: usize) -> bool {
    if vi.count_ones() != vj.count_ones() {
        return false;
    }
    let mut order = vec![i];
    order.extend(bits(vi).filter(|&v| v != i));
    let mut map = [0usize; MAX_POINTS];
    marked_iso_rec(g, &order, vj, 0, &mut map, 0, j, vi)
}

/// Is the subgraph induced on `vi`, marked at `i`, isomorphic to the one induced on `vj`,
/// marked at `j`? That is: a bijection `vi -> vj` sending `i` to `j` and preserving
/// adjacency of every pair. Backtracking search with the induced degree as a necessary
/// condition (it never rejects a true isomorphism). Both sets must lie below bit n and
/// contain their marked point.
///
/// Barbour-Smolin Sec. 4; TFQ-2640 Statement ("marked neighbourhoods ... isomorphic");
/// same definition as `rooted_iso` in the independent Python check.
pub fn marked_isomorphic(
    g: &Graph,
    vi: u32,
    i: usize,
    vj: u32,
    j: usize,
) -> Result<bool, GraphError> {
    g.check_point(i)?;
    g.check_point(j)?;
    let full = (1u32 << g.n) - 1;
    if vi & !full != 0 || vj & !full != 0 || vi >> i & 1 == 0 || vj >> j & 1 == 0 {
        return Err(GraphError::BadPointSet);
    }
    Ok(marked_iso(g, vi, i, vj, j))
}

fn indifference_unchecked(g: &Graph, i: usize, j: usize) -> Option<usize> {
    (0..g.n).find(|&m| {
        let r = if mutant!(RadiusOffByOne) {
            m.saturating_sub(1)
        } else {
            m
        };
        !marked_iso(g, within(g, i, r), i, within(g, j, r), j)
    })
}

/// The relative indifference K_ij: the least m at which the marked m-th neighbourhoods
/// of `i` and `j` are not isomorphic, searched over m = 0, ..., n-1; `None` if they are
/// isomorphic at every such m (i and j indiscernible). Requires i != j.
///
/// Barbour-Smolin Sec. 4; TFQ-2640 Statement ("K_ij is the least m ... not isomorphic";
/// "each K_ij is an integer at most N - 1 or undefined").
pub fn indifference(g: &Graph, i: usize, j: usize) -> Result<Option<usize>, GraphError> {
    g.check_point(i)?;
    g.check_point(j)?;
    if i == j {
        return Err(GraphError::SamePoint);
    }
    Ok(indifference_unchecked(g, i, j))
}

/// The table of all K_ij of one graph. It can only be produced by `indifference_table`, so
/// it always has n >= 2 rows and columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndifferenceTable {
    n: usize,
    k: Vec<Option<usize>>,
}

impl IndifferenceTable {
    /// K_ij for i != j (`Some(None)` when undefined); `Err` when a point is out of range or i = j.
    pub fn k(&self, i: usize, j: usize) -> Result<Option<usize>, GraphError> {
        for p in [i, j] {
            if p >= self.n {
                return Err(GraphError::PointOutOfRange { point: p, n: self.n });
            }
        }
        if i == j {
            return Err(GraphError::SamePoint);
        }
        Ok(self.k.get(i * self.n + j).copied().flatten())
    }

    /// Number of points.
    pub fn n(&self) -> usize {
        self.n
    }
}

/// All K_ij of `g`.
pub fn indifference_table(g: &Graph) -> IndifferenceTable {
    let n = g.n;
    let mut k = vec![None; n * n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                k[i * n + j] = indifference_unchecked(g, i, j);
            }
        }
    }
    IndifferenceTable { n, k }
}

/// A graph is Leibnizian when every K_ij (i != j) is defined (TFQ-2640 Statement).
pub fn is_leibnizian(table: &IndifferenceTable) -> bool {
    let n = table.n;
    (0..n).all(|i| (0..n).all(|j| i == j || matches!(table.k(i, j), Ok(Some(_)))))
}

/// R_i = max over j != i of K_ij; `None` if some K_ij is undefined or `i` is out of range.
/// Barbour-Smolin Sec. 4; TFQ-2640 Statement.
pub fn r_value(table: &IndifferenceTable, i: usize) -> Option<usize> {
    let mut best: Option<usize> = None;
    for j in 0..table.n {
        if j != i && !(mutant!(RLowerOnly) && j > i) {
            let k = table.k(i, j).ok()??;
            best = Some(match best {
                None => k,
                Some(b) if mutant!(RMin) => b.min(k),
                Some(b) => b.max(k),
            });
        }
    }
    best
}

/// The variety V' = sum_i 1/R_i as an exact rational (Barbour-Smolin eq. 5; TFQ-2640);
/// `None` if the graph is not Leibnizian (R_i = 0 cannot occur: K_ij >= 1 because the
/// marked 0-th neighbourhoods are single marked points).
pub fn variety(table: &IndifferenceTable) -> Option<BigRational> {
    let mut v = BigRational::from_integer(BigInt::from(0));
    for i in 0..table.n {
        let r = r_value(table, i).filter(|&r| r > 0)?;
        v += BigRational::new(BigInt::from(1), BigInt::from(r));
    }
    Some(v)
}

fn aut_rec(g: &Graph, idx: usize, map: &mut [usize; MAX_POINTS], used: u32) -> u64 {
    if idx == g.n {
        return 1;
    }
    let mut total = 0;
    for c in 0..g.n {
        if used >> c & 1 == 1 {
            continue;
        }
        let skip_last = mutant!(AutSkipsLastPair);
        if (0..idx).all(|k| (skip_last && k + 1 == idx) || (g.adj[idx] >> k & 1) == (g.adj[c] >> map[k] & 1)) {
            map[idx] = c;
            total += aut_rec(g, idx + 1, map, used | 1 << c);
        }
    }
    total
}

/// The order of the automorphism group: the number of permutations p of the points with
/// (p(a) ~ p(b)) iff (a ~ b) for all pairs. Counted by backtracking over partial maps that
/// are adjacency-consistent; it uses no neighbourhood or K_ij data, so it is independent of
/// the Leibnizian test. Worst case n! leaves (the complete graph), at most 11! here.
/// TFQ-2640 Statement ("its automorphism group is trivial").
pub fn automorphism_count(g: &Graph) -> u64 {
    let mut map = [0usize; MAX_POINTS];
    aut_rec(g, 0, &mut map, 0)
}

/// One round of colour refinement: the new colour of a point is the rank of its signature
/// (old colour, sorted old colours of its neighbours) among the sorted distinct signatures.
fn refine_colours(g: &Graph) -> Vec<usize> {
    let n = g.n;
    let mut col = vec![0usize; n];
    let mut classes = 1;
    loop {
        let sigs: Vec<(usize, Vec<usize>)> = (0..n)
            .map(|v| {
                let mut nc: Vec<usize> = bits(g.adj[v]).map(|u| col[u]).collect();
                nc.sort();
                (col[v], nc)
            })
            .collect();
        let mut new = vec![0usize; n];
        let count;
        if mutant!(ColoursFirstAppearance) {
            // not isomorphism-invariant: ranks follow the order of first appearance
            let mut seen: Vec<&(usize, Vec<usize>)> = Vec::new();
            for (v, s) in sigs.iter().enumerate() {
                let pos = seen.iter().position(|t| *t == s).unwrap_or_else(|| {
                    seen.push(s);
                    seen.len() - 1
                });
                new[v] = pos;
            }
            count = seen.len();
        } else {
            // sort the points by signature and give equal signatures equal ranks
            let mut idx: Vec<usize> = (0..n).collect();
            idx.sort_by(|&a, &b| sigs[a].cmp(&sigs[b]));
            let mut rank = 0usize;
            let mut prev: Option<usize> = None;
            for &v in &idx {
                if let Some(p) = prev {
                    if sigs[p] != sigs[v] {
                        rank += 1;
                    }
                }
                new[v] = rank;
                prev = Some(v);
            }
            count = rank + 1;
        }
        col = new;
        if count == classes {
            return col;
        }
        classes = count;
    }
}

fn canon_rec(
    g: &Graph,
    cells: &[usize],
    by_cell: &[Vec<usize>],
    pos: usize,
    order: &mut Vec<usize>,
    used: u32,
    best: &mut u64,
) {
    if pos == g.n {
        let m = relabelled_mask(g, order);
        if m < *best {
            *best = m;
        }
        return;
    }
    for &v in &by_cell[cells[pos]] {
        if used >> v & 1 == 0 {
            order.push(v);
            canon_rec(g, cells, by_cell, pos + 1, order, used | 1 << v, best);
            order.pop();
            if mutant!(CanonNoBranching) {
                break;
            }
        }
    }
}

/// Canonical form for counting unlabelled graphs: the least edge mask over all relabellings
/// that respect the colour-refinement classes (classes are ordered by an isomorphism-invariant
/// rule, so two graphs are isomorphic iff their canonical masks are equal). Worst case the
/// product of the factorials of the class sizes (at most n!).
pub fn canonical_form(g: &Graph) -> u64 {
    let col = refine_colours(g);
    let ncol = col.iter().max().map_or(0, |m| m + 1);
    let mut by_cell = vec![Vec::new(); ncol];
    for (v, &c) in col.iter().enumerate() {
        by_cell[c].push(v);
    }
    // position p belongs to the cell of the p-th vertex in colour order
    let mut cells = Vec::new();
    for (c, members) in by_cell.iter().enumerate() {
        for _ in members {
            cells.push(c);
        }
    }
    let mut best = u64::MAX;
    canon_rec(g, &cells, &by_cell, 0, &mut Vec::new(), 0, &mut best);
    best
}

/// Partial result over a range of masks. `classes` maps the canonical form of each connected
/// Leibnizian graph met to its variety.
#[derive(Clone, Debug, Default)]
struct Tally {
    connected: u64,
    leibnizian: u64,
    trivial_aut: u64,
    /// Masks where "Leibnizian" and "trivial automorphism group" disagree.
    mismatches: Vec<u64>,
    max_variety: Option<BigRational>,
    classes: HashMap<u64, BigRational>,
}

impl Tally {
    /// Record the variety of a class; an error if the class already has a different one.
    fn add_class(&mut self, canon: u64, v: BigRational) -> Result<(), GraphError> {
        match self.classes.get(&canon) {
            Some(old) if *old != v => Err(GraphError::ClassConflict),
            _ => {
                self.classes.insert(canon, v);
                Ok(())
            }
        }
    }

    /// Add another partial result; the maximum variety is the larger of the two; an error
    /// if one canonical form has two different varieties.
    fn merge(&mut self, o: Tally) -> Result<(), GraphError> {
        self.connected += o.connected;
        self.leibnizian += o.leibnizian;
        self.trivial_aut += o.trivial_aut;
        self.mismatches.extend(o.mismatches);
        if mutant!(TallyOverwrite) {
            self.classes = o.classes;
        } else {
            for (c, v) in o.classes {
                self.add_class(c, v)?;
            }
        }
        if let Some(v) = o.max_variety {
            let replace = if mutant!(MergeKeepsFirstMax) {
                self.max_variety.is_none()
            } else {
                self.max_variety.as_ref().map_or(true, |b| v > *b)
            };
            if replace {
                self.max_variety = Some(v);
            }
        }
        Ok(())
    }
}

/// Evaluate every labelled graph with mask in `lo..hi` on `n` points. For each connected one
/// both the Leibnizian test and the automorphism count are computed and compared.
fn enumerate_range(n: usize, lo: u64, hi: u64) -> Result<Tally, GraphError> {
    let mut t = Tally::default();
    for mask in lo..hi {
        let g = Graph::from_mask(n, mask)?;
        if !is_connected(&g) {
            continue;
        }
        t.connected += 1;
        let table = indifference_table(&g);
        let leib = is_leibnizian(&table);
        let trivial = automorphism_count(&g) == 1;
        if trivial {
            t.trivial_aut += 1;
        }
        if leib != trivial {
            t.mismatches.push(mask);
        }
        if leib {
            t.leibnizian += 1;
            let v = variety(&table).ok_or(GraphError::VarietyMissing)?;
            if t.max_variety.as_ref().map_or(true, |b| v > *b) {
                t.max_variety = Some(v.clone());
            }
            t.add_class(canonical_form(&g), v)?;
        }
    }
    Ok(t)
}

/// The full account for `n` points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub n: usize,
    /// 2^(n(n-1)/2).
    pub labelled: u64,
    pub connected: u64,
    pub leibnizian: u64,
    pub trivial_aut: u64,
    /// Masks where Leibnizian and trivial-automorphism-group disagree (should be empty).
    pub disagreements: Vec<u64>,
    /// leibnizian / n! and the remainder (the remainder is 0 when every orbit is regular).
    pub orbit_count: u64,
    pub orbit_remainder: u64,
    /// Number of distinct canonical forms among the connected Leibnizian graphs.
    pub canonical_count: u64,
    pub max_variety: Option<BigRational>,
    /// Variety of each unlabelled connected Leibnizian graph, with multiplicity.
    pub variety_multiset: BTreeMap<BigRational, u64>,
}

/// Pure assembly of the census from the merged tally of all masks.
fn assemble_census(n: usize, labelled: u64, t: Tally) -> Census {
    let fact: u64 = (1..=n as u64).product();
    let mut multiset = BTreeMap::new();
    for v in t.classes.values() {
        *multiset.entry(v.clone()).or_insert(0u64) += 1;
    }
    let orbit_count = t.leibnizian / fact;
    let canonical_count = if mutant!(CensusTautology) {
        orbit_count
    } else {
        t.classes.len() as u64
    };
    Census {
        n,
        labelled,
        connected: t.connected,
        leibnizian: t.leibnizian,
        trivial_aut: t.trivial_aut,
        disagreements: t.mismatches,
        orbit_count,
        orbit_remainder: t.leibnizian % fact,
        canonical_count,
        max_variety: t.max_variety,
        variety_multiset: multiset,
    }
}

fn census_inner(
    n: usize,
    threads: usize,
    allowance: u64,
    inject_spawn_failure: Option<usize>,
) -> Result<Census, GraphError> {
    check_n(n)?;
    let pairs = pair_count(n).ok_or(GraphError::Overflow)?;
    let total = 1u64 << pairs;
    if total > allowance {
        return Err(GraphError::TooLarge { n, masks: total, allowance });
    }
    let avail = std::thread::available_parallelism().map_or(1, |p| p.get());
    let masks_cap = usize::try_from(total).unwrap_or(usize::MAX);
    let threads = threads.max(1).min(avail).min(masks_cap);
    let chunk = total.div_ceil(threads as u64);
    let mut t = Tally::default();
    let mut failure: Option<GraphError> = None;
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for k in 0..threads {
            let lo = (k as u64 * chunk).min(total);
            let hi = ((k as u64 + 1) * chunk).min(total);
            let h = if inject_spawn_failure == Some(k) {
                Err(GraphError::SpawnFailed)
            } else {
                std::thread::Builder::new()
                    .spawn_scoped(s, move || enumerate_range(n, lo, hi))
                    .map_err(|_| GraphError::SpawnFailed)
            };
            handles.push(h);
        }
        for h in handles {
            let outcome = match h {
                Err(e) => Err(e),
                Ok(h) => match h.join() {
                    Ok(Ok(part)) => t.merge(part),
                    Ok(Err(e)) => Err(e),
                    Err(_) => Err(GraphError::WorkerFailed),
                },
            };
            if let Err(e) = outcome {
                failure.get_or_insert(e);
            }
        }
    });
    match failure {
        Some(e) => Err(e),
        None => Ok(assemble_census(n, total, t)),
    }
}

/// Run the census over all 2^(n(n-1)/2) masks with the default allowance (n <= 8). The
/// thread count is capped at the available parallelism and at the number of masks.
pub fn census(n: usize, threads: usize) -> Result<Census, GraphError> {
    census_inner(n, threads, DEFAULT_MASK_ALLOWANCE, None)
}

/// As `census`, with an explicit allowance of labelled graphs (a larger n needs a larger one).
pub fn census_with_allowance(
    n: usize,
    threads: usize,
    allowance: u64,
) -> Result<Census, GraphError> {
    census_inner(n, threads, allowance, None)
}

fn default_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |p| p.get())
}

fn py_bool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

/// The text printed by `checks/independent/var-graph-leibniz-iff-asymmetric.py` for
/// N = 2..=`max_n` (2 <= max_n <= 6, the range where the Python check has expected values):
/// one line per N, disagreement lines if any, and a final PASS or FAIL.
pub fn render_leibniz_report(max_n: usize) -> Result<String, GraphError> {
    if !(2..=6).contains(&max_n) {
        return Err(GraphError::ReportRange(max_n));
    }
    let expected_unlabelled = [0u64, 0, 0, 0, 8]; // N = 2..=6
    let mut out = String::new();
    let mut ok = true;
    for n in 2..=max_n {
        let c = census(n, default_threads())?;
        for &mask in &c.disagreements {
            let g = Graph::from_mask(n, mask)?;
            let leib = is_leibnizian(&indifference_table(&g));
            let trivial = automorphism_count(&g) == 1;
            out.push_str(&format!(
                "N={n} mask={mask}: Leibnizian={} trivial automorphisms={}\n",
                py_bool(leib),
                py_bool(trivial)
            ));
            ok = false;
        }
        let best = c
            .max_variety
            .as_ref()
            .map_or("None".to_string(), |v| v.to_string());
        out.push_str(&format!(
            "N={n}: labelled Leibnizian={} unlabelled={} max V'={best}\n",
            c.leibnizian, c.orbit_count
        ));
        ok &= c.orbit_remainder == 0 && Some(&c.orbit_count) == expected_unlabelled.get(n - 2);
    }
    out.push_str(if ok { "PASS\n" } else { "FAIL\n" });
    Ok(out)
}

/// The census report for `n` points (no timing line): counts, both unlabelled counts, the
/// maximum variety, the variety multiset, and a final PASS (no disagreement, zero orbit
/// remainder, canonical count equal to orbit count) or FAIL.
pub fn render_census_report(n: usize, threads: usize) -> Result<String, GraphError> {
    let c = census(n, threads)?;
    let mut out = String::new();
    out.push_str(&format!("N={n}: labelled graphs={}\n", c.labelled));
    out.push_str(&format!("N={n}: connected labelled graphs={}\n", c.connected));
    out.push_str(&format!("N={n}: labelled Leibnizian={}\n", c.leibnizian));
    out.push_str(&format!(
        "N={n}: labelled with trivial automorphism group={}\n",
        c.trivial_aut
    ));
    out.push_str(&format!(
        "N={n}: Leibnizian / trivial-automorphism disagreements={}\n",
        c.disagreements.len()
    ));
    out.push_str(&format!(
        "N={n}: unlabelled by orbit count (labelled/{n}!)={} remainder={}\n",
        c.orbit_count, c.orbit_remainder
    ));
    out.push_str(&format!(
        "N={n}: unlabelled by canonical forms={}\n",
        c.canonical_count
    ));
    out.push_str(&format!(
        "N={n}: max V'={}\n",
        c.max_variety
            .as_ref()
            .map_or("None".to_string(), |v| v.to_string())
    ));
    let parts: Vec<String> = c
        .variety_multiset
        .iter()
        .map(|(v, k)| format!("{v}:{k}"))
        .collect();
    out.push_str(&format!(
        "N={n}: V' multiset over unlabelled classes {{{}}}\n",
        parts.join(", ")
    ));
    let ok = c.disagreements.is_empty()
        && c.orbit_remainder == 0
        && c.canonical_count == c.orbit_count;
    out.push_str(if ok { "PASS\n" } else { "FAIL\n" });
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const N6_TEXT: &str = include_str!("../../../../dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt");
    const N7_TEXT: &str = include_str!("../../../../dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt");
    const RECEIPT: &str = include_str!("../../../../dag/derivations/evidence/least_action/variety_graph_engine/mutation_receipt.json");

    fn from_edges(n: usize, edges: &[(usize, usize)]) -> Graph {
        let mut mask = 0u64;
        for &(a, b) in edges {
            let (a, b) = if a < b { (a, b) } else { (b, a) };
            mask |= 1 << pair_index(n, a, b).unwrap();
        }
        Graph::from_mask(n, mask).unwrap()
    }

    fn rat(p: i64, q: i64) -> BigRational {
        BigRational::new(BigInt::from(p), BigInt::from(q))
    }

    fn r_all(g: &Graph) -> Vec<Option<usize>> {
        let t = indifference_table(g);
        (0..g.n()).map(|i| r_value(&t, i)).collect()
    }

    fn permutations(n: usize) -> Vec<Vec<usize>> {
        fn rec(cur: &mut Vec<usize>, left: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if left.is_empty() {
                out.push(cur.clone());
                return;
            }
            for k in 0..left.len() {
                let v = left.remove(k);
                cur.push(v);
                rec(cur, left, out);
                cur.pop();
                left.insert(k, v);
            }
        }
        let mut out = Vec::new();
        rec(&mut Vec::new(), &mut (0..n).collect(), &mut out);
        out
    }

    fn six_point() -> Graph {
        from_edges(6, &[(0, 1), (1, 2), (0, 2), (1, 5), (2, 3), (3, 4)])
    }

    fn seven_tree() -> Graph {
        from_edges(7, &[(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6)])
    }

    fn tally_with(max: Option<BigRational>, classes: &[(u64, BigRational)]) -> Tally {
        let mut t = Tally {
            max_variety: max,
            ..Tally::default()
        };
        for (c, v) in classes {
            t.classes.insert(*c, v.clone());
        }
        t
    }

    /// Every check that kills a mutant. Returns the names of the checks that fail.
    fn battery() -> Vec<&'static str> {
        let mut failed = Vec::new();
        let mut chk = |name: &'static str, ok: bool| {
            if !ok {
                failed.push(name);
            }
        };
        let path5 = from_edges(5, &[(0, 1), (1, 2), (2, 3), (3, 4)]);
        chk("mark decides", marked_isomorphic(&path5, 0b00111, 1, 0b00111, 0) == Ok(false));
        chk("same mark iso", marked_isomorphic(&path5, 0b00111, 1, 0b00111, 1) == Ok(true));
        chk("ends iso", marked_isomorphic(&path5, 0b00111, 0, 0b11100, 4) == Ok(true));
        let p3 = from_edges(3, &[(0, 1), (1, 2)]);
        let tp3 = indifference_table(&p3);
        chk("K p3", tp3.k(0, 1) == Ok(Some(1)) && tp3.k(0, 2) == Ok(None));
        chk("aut p3", automorphism_count(&p3) == 2);
        let tri = from_edges(3, &[(0, 1), (1, 2), (0, 2)]);
        chk("aut triangle", automorphism_count(&tri) == 6);
        let six = six_point();
        chk("aut six", automorphism_count(&six) == 1);
        chk(
            "R six",
            r_all(&six) == vec![Some(1), Some(2), Some(2), Some(1), Some(2), Some(2)],
        );
        chk("V six", variety(&indifference_table(&six)) == Some(rat(4, 1)));
        let tree = seven_tree();
        chk(
            "R tree",
            r_all(&tree) == vec![Some(1), Some(2), Some(2), Some(3), Some(2), Some(2), Some(3)],
        );
        chk("V tree", variety(&indifference_table(&tree)) == Some(rat(11, 3)));
        let star = from_edges(4, &[(0, 1), (0, 2), (0, 3)]);
        let ts = indifference_table(&star);
        chk("K star", ts.k(0, 1) == Ok(Some(1)) && ts.k(1, 2) == Ok(None));
        let c = canonical_form(&six);
        chk(
            "canon six",
            [[5usize, 4, 3, 2, 1, 0], [1, 2, 3, 4, 5, 0], [3, 0, 5, 1, 2, 4]]
                .iter()
                .all(|p| {
                    mask_of_relabelled(&six, p)
                        .and_then(|m| Graph::from_mask(6, m))
                        .map(|h| canonical_form(&h) == c)
                        .unwrap_or(false)
                }),
        );
        let paw = from_edges(4, &[(0, 1), (1, 2), (0, 2), (2, 3)]);
        let cp = canonical_form(&paw);
        chk(
            "canon paw",
            permutations(4).iter().all(|p| {
                mask_of_relabelled(&paw, p)
                    .and_then(|m| Graph::from_mask(4, m))
                    .map(|h| canonical_form(&h) == cp)
                    .unwrap_or(false)
            }),
        );
        let mut forms = std::collections::HashSet::new();
        for mask in 0..(1u64 << 10) {
            if let Ok(g) = Graph::from_mask(5, mask) {
                forms.insert(canonical_form(&g));
            }
        }
        chk("34 classes", forms.len() == 34);
        let h = from_edges(4, &[(0, 1), (1, 2)]);
        chk("disconnected last point", !is_connected(&h) && is_connected(&path5));
        let mut a = tally_with(Some(rat(4, 1)), &[(1, rat(4, 1))]);
        let b = tally_with(Some(rat(6, 1)), &[(2, rat(6, 1))]);
        let merged = a.merge(b);
        chk(
            "merge max and classes",
            merged.is_ok() && a.max_variety == Some(rat(6, 1)) && a.classes.len() == 2,
        );
        let mut t = tally_with(None, &[(1, rat(4, 1)), (2, rat(5, 1))]);
        t.leibnizian = 15_120;
        let ce = assemble_census(7, 1 << 21, t);
        chk("assembly", ce.orbit_count == 3 && ce.canonical_count == 2);
        match enumerate_range(5, 0, 1 << 10) {
            Ok(t) => chk(
                "enumerate 5",
                t.connected == 728 && t.leibnizian == 0 && t.mismatches.is_empty(),
            ),
            Err(_) => chk("enumerate 5", false),
        }
        match enumerate_range(6, 0, 1 << 15) {
            Ok(t) => chk(
                "enumerate 6",
                t.connected == 26704
                    && t.leibnizian == 5760
                    && t.mismatches.is_empty()
                    && t.classes.len() == 8
                    && t.max_variety == Some(rat(6, 1)),
            ),
            Err(_) => chk("enumerate 6", false),
        }
        failed
    }

    struct MutantGuard;
    impl MutantGuard {
        fn set(m: Mutant) -> MutantGuard {
            MUTANT.with(|c| c.set(m));
            MutantGuard
        }
    }
    impl Drop for MutantGuard {
        fn drop(&mut self) {
            MUTANT.with(|c| c.set(Mutant::None));
        }
    }

    const MUTANTS: [(Mutant, &str); 12] = [
        (Mutant::MarkNotFixed, "marked point not fixed"),
        (Mutant::RMin, "R_i = min instead of max"),
        (Mutant::RadiusOffByOne, "radius off by one"),
        (Mutant::AutSkipsLastPair, "automorphism check skips the pair (idx-1, idx) at every step"),
        (Mutant::CanonNoBranching, "canonical search without branching"),
        (Mutant::MergeKeepsFirstMax, "merge keeps the first maximum"),
        (Mutant::ConnIgnoresLastPoint, "connectivity ignores the last point"),
        (Mutant::DegreeWrongSet, "degree pruning against the wrong set"),
        (Mutant::RLowerOnly, "R_i over j < i only"),
        (Mutant::ColoursFirstAppearance, "colours by first appearance"),
        (Mutant::CensusTautology, "census canonical count set to the orbit count"),
        (Mutant::TallyOverwrite, "tally merge overwrites the classes"),
    ];

    fn receipt_text(results: &[(Mutant, &str, bool)]) -> String {
        let killed = results.iter().filter(|r| r.2).count();
        let total = results.len();
        let mut s = String::from("{\n  \"date\": \"2026-11-11\",\n  \"mutants\": [\n");
        for (k, (_, name, dead)) in results.iter().enumerate() {
            s.push_str(&format!(
                "    {{\"name\": \"{name}\", \"killed\": {dead}}}{}\n",
                if k + 1 < total { "," } else { "" }
            ));
        }
        s.push_str(&format!(
            "  ],\n  \"killed\": {killed},\n  \"survived\": {},\n  \"total\": {total},\n  \"R\": \"{killed}/{total}\"\n}}\n",
            total - killed
        ));
        s
    }

    fn evidence_path(name: &str) -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../dag/derivations/evidence/least_action/variety_graph_engine")
            .join(name)
    }

    #[test]
    fn control_battery_passes_without_a_mutant() {
        assert_eq!(battery(), Vec::<&str>::new());
    }

    /// Every named mutant is applied in turn; a mutant is killed when some check fails or
    /// the code panics. The outcome is compared with the committed receipt.
    #[test]
    fn mutation_campaign_matches_receipt() {
        let mut results = Vec::new();
        for (m, name) in MUTANTS {
            let _g = MutantGuard::set(m);
            let dead = match std::panic::catch_unwind(battery) {
                Ok(failed) => !failed.is_empty(),
                Err(_) => true,
            };
            results.push((m, name, dead));
        }
        let text = receipt_text(&results);
        if std::env::var("WRITE_EVIDENCE").is_ok() {
            std::fs::write(evidence_path("mutation_receipt.json"), &text).unwrap();
        }
        let survivors: Vec<_> = results.iter().filter(|r| !r.2).map(|r| r.1).collect();
        assert!(survivors.is_empty(), "surviving mutants: {survivors:?}");
        assert_eq!(text, RECEIPT);
    }

    #[test]
    fn pair_index_matches_combinations_order() {
        let n = 6;
        let mut bit = 0;
        for a in 0..n {
            for b in (a + 1)..n {
                assert_eq!(pair_index(n, a, b), Some(bit));
                bit += 1;
            }
        }
        assert_eq!(Some(bit), pair_count(n));
        assert_eq!(pair_index(n, 2, 2), None);
        assert_eq!(pair_index(n, 3, 6), None);
        assert_eq!(pair_count(0), None);
        assert_eq!(pair_count(1), Some(0));
        assert_eq!(pair_count(usize::MAX), None);
        assert_eq!(pair_index(usize::MAX, usize::MAX - 2, usize::MAX - 1), None);
        assert_eq!(pair_index(usize::MAX, 0, usize::MAX - 1), Some(usize::MAX - 2));
    }

    #[test]
    fn path_on_three_points() {
        let g = from_edges(3, &[(0, 1), (1, 2)]);
        assert!(is_connected(&g));
        assert_eq!(automorphism_count(&g), 2);
        let t = indifference_table(&g);
        assert_eq!(t.k(0, 1), Ok(Some(1)));
        assert_eq!(t.k(1, 0), Ok(Some(1)));
        assert_eq!(t.k(1, 2), Ok(Some(1)));
        assert_eq!(t.k(0, 2), Ok(None));
        assert_eq!(t.k(2, 0), Ok(None));
        assert!(!is_leibnizian(&t));
        assert_eq!(variety(&t), None);
        assert_eq!(r_value(&t, 0), None);
        assert_eq!(r_value(&t, 1), Some(1));
        assert_eq!(r_value(&t, 9), None);
        assert_eq!(t.k(0, 0), Err(GraphError::SamePoint));
        assert_eq!(t.k(0, 3), Err(GraphError::PointOutOfRange { point: 3, n: 3 }));
        assert_eq!(t.n(), 3);
    }

    #[test]
    fn triangle() {
        let g = from_edges(3, &[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(automorphism_count(&g), 6);
        let t = indifference_table(&g);
        for i in 0..3 {
            for j in 0..3 {
                if i != j {
                    assert_eq!(t.k(i, j), Ok(None));
                }
            }
        }
        assert!(!is_leibnizian(&t));
    }

    #[test]
    fn star_on_four_points() {
        let g = from_edges(4, &[(0, 1), (0, 2), (0, 3)]);
        assert_eq!(automorphism_count(&g), 6);
        let t = indifference_table(&g);
        assert_eq!(t.k(0, 1), Ok(Some(1)));
        assert_eq!(t.k(1, 2), Ok(None));
        assert!(!is_leibnizian(&t));
    }

    #[test]
    fn disconnected_graph_detected() {
        assert!(!is_connected(&from_edges(4, &[(0, 1), (2, 3)])));
        assert!(!is_connected(&from_edges(4, &[(0, 1), (1, 2)])));
    }

    #[test]
    fn distances_on_a_path() {
        let g = from_edges(4, &[(0, 1), (1, 2), (2, 3)]);
        assert_eq!(distances(&g, 0).unwrap(), vec![Some(0), Some(1), Some(2), Some(3)]);
        let h = from_edges(4, &[(0, 1), (2, 3)]);
        assert_eq!(distances(&h, 0).unwrap(), vec![Some(0), Some(1), None, None]);
    }

    #[test]
    fn marked_neighbourhoods_of_path_ends() {
        let g = from_edges(5, &[(0, 1), (1, 2), (2, 3), (3, 4)]);
        assert_eq!(within_radius(&g, 0, 0).unwrap(), 0b00001);
        assert_eq!(within_radius(&g, 0, 2).unwrap(), 0b00111);
        assert_eq!(within_radius(&g, 2, 1).unwrap(), 0b01110);
        assert!(marked_isomorphic(&g, 0b00111, 0, 0b11100, 4).unwrap());
        assert!(!marked_isomorphic(&g, 0b00011, 0, 0b00111, 1).unwrap());
    }

    #[test]
    fn the_mark_decides() {
        let g = from_edges(5, &[(0, 1), (1, 2), (2, 3), (3, 4)]);
        assert!(!marked_isomorphic(&g, 0b00111, 1, 0b00111, 0).unwrap());
        assert!(marked_isomorphic(&g, 0b00111, 1, 0b00111, 1).unwrap());
    }

    #[test]
    fn smallest_asymmetric_graph_six_points() {
        let g = six_point();
        assert!(is_connected(&g));
        assert_eq!(automorphism_count(&g), 1);
        let t = indifference_table(&g);
        assert!(is_leibnizian(&t));
        assert_eq!(
            r_all(&g),
            vec![Some(1), Some(2), Some(2), Some(1), Some(2), Some(2)]
        );
        assert_eq!(variety(&t), Some(rat(4, 1)));
    }

    #[test]
    fn asymmetric_tree_seven_points() {
        let g = seven_tree();
        assert_eq!(automorphism_count(&g), 1);
        let t = indifference_table(&g);
        assert!(is_leibnizian(&t));
        assert_eq!(
            r_all(&g),
            vec![Some(1), Some(2), Some(2), Some(3), Some(2), Some(2), Some(3)]
        );
        assert_eq!(variety(&t), Some(rat(11, 3)));
    }

    #[test]
    fn canonical_form_is_invariant_under_relabelling() {
        let g = six_point();
        let c = canonical_form(&g);
        for p in [[5usize, 4, 3, 2, 1, 0], [1, 2, 3, 4, 5, 0], [3, 0, 5, 1, 2, 4]] {
            let h = Graph::from_mask(6, mask_of_relabelled(&g, &p).unwrap()).unwrap();
            assert_eq!(canonical_form(&h), c);
        }
        let other = from_edges(6, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]);
        assert_ne!(canonical_form(&other), c);
    }

    #[test]
    fn canonical_form_on_symmetric_graphs() {
        let paw = from_edges(4, &[(0, 1), (1, 2), (0, 2), (2, 3)]);
        let c4 = canonical_form(&paw);
        for p in permutations(4) {
            let h = Graph::from_mask(4, mask_of_relabelled(&paw, &p).unwrap()).unwrap();
            assert_eq!(canonical_form(&h), c4);
        }
        let c6 = from_edges(6, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]);
        let cc = canonical_form(&c6);
        for p in permutations(6) {
            let h = Graph::from_mask(6, mask_of_relabelled(&c6, &p).unwrap()).unwrap();
            assert_eq!(canonical_form(&h), cc);
        }
        let mut forms = std::collections::HashSet::new();
        for mask in 0..(1u64 << 10) {
            forms.insert(canonical_form(&Graph::from_mask(5, mask).unwrap()));
        }
        assert_eq!(forms.len(), 34);
    }

    #[test]
    fn merge_keeps_the_larger_maximum_from_a_later_chunk() {
        let mut a = tally_with(Some(rat(4, 1)), &[]);
        a.connected = 1;
        let mut b = tally_with(Some(rat(6, 1)), &[]);
        b.connected = 2;
        b.mismatches = vec![9];
        a.merge(b).unwrap();
        assert_eq!(a.max_variety, Some(rat(6, 1)));
        assert_eq!(a.connected, 3);
        assert_eq!(a.mismatches, vec![9]);
        let mut c = tally_with(Some(rat(6, 1)), &[]);
        c.merge(tally_with(Some(rat(4, 1)), &[])).unwrap();
        assert_eq!(c.max_variety, Some(rat(6, 1)));
        let mut d = Tally::default();
        d.merge(tally_with(Some(rat(4, 1)), &[])).unwrap();
        assert_eq!(d.max_variety, Some(rat(4, 1)));
    }

    #[test]
    fn merge_unions_classes_and_detects_conflicts() {
        let mut a = tally_with(None, &[(1, rat(4, 1))]);
        a.merge(tally_with(None, &[(2, rat(5, 1)), (1, rat(4, 1))])).unwrap();
        assert_eq!(a.classes.len(), 2);
        assert_eq!(
            a.merge(tally_with(None, &[(1, rat(5, 1))])),
            Err(GraphError::ClassConflict)
        );
        let mut t = Tally::default();
        t.add_class(7, rat(1, 1)).unwrap();
        assert_eq!(t.add_class(7, rat(2, 1)), Err(GraphError::ClassConflict));
        assert!(t.add_class(7, rat(1, 1)).is_ok());
    }

    /// The census is assembled from the tally by a pure function: a made-up tally whose
    /// class count differs from labelled / n! shows the two counts are separate quantities.
    #[test]
    fn assembly_is_pure_and_keeps_the_two_counts_apart() {
        let mut t = tally_with(Some(rat(5, 1)), &[(1, rat(4, 1)), (2, rat(5, 1))]);
        t.connected = 20_000;
        t.leibnizian = 15_121; // 3 * 5040 + 1
        t.trivial_aut = 15_121;
        t.mismatches = vec![3];
        let c = assemble_census(7, 1 << 21, t);
        assert_eq!(c.orbit_count, 3);
        assert_eq!(c.orbit_remainder, 1);
        assert_eq!(c.canonical_count, 2);
        assert_eq!(c.labelled, 2_097_152);
        assert_eq!(c.disagreements, vec![3]);
        let expected: BTreeMap<BigRational, u64> =
            [(rat(4, 1), 1), (rat(5, 1), 1)].into_iter().collect();
        assert_eq!(c.variety_multiset, expected);
    }

    #[test]
    fn typed_errors_instead_of_panics() {
        assert_eq!(Graph::from_mask(1, 0), Err(GraphError::TooFewPoints(1)));
        assert_eq!(Graph::from_mask(0, 0), Err(GraphError::TooFewPoints(0)));
        assert_eq!(Graph::from_mask(12, 0), Err(GraphError::TooManyPoints(12)));
        assert_eq!(Graph::from_mask(3, 8), Err(GraphError::MaskTooLarge));
        assert_eq!(Graph::new(3, &[0, 0]), Err(GraphError::BadAdjacency));
        assert_eq!(Graph::new(3, &[0b010, 0, 0]), Err(GraphError::BadAdjacency));
        assert_eq!(Graph::new(3, &[0b001, 0, 0]), Err(GraphError::BadAdjacency));
        assert_eq!(Graph::new(3, &[0b1010, 0b001, 0]), Err(GraphError::BadAdjacency));
        assert!(Graph::new(3, &[0b010, 0b101, 0b010]).is_ok());
        assert_eq!(Graph::new(1, &[0]), Err(GraphError::TooFewPoints(1)));
        let g = from_edges(3, &[(0, 1), (1, 2)]);
        assert_eq!(distances(&g, 3), Err(GraphError::PointOutOfRange { point: 3, n: 3 }));
        assert_eq!(within_radius(&g, 7, 1), Err(GraphError::PointOutOfRange { point: 7, n: 3 }));
        assert_eq!(indifference(&g, 0, 0), Err(GraphError::SamePoint));
        assert_eq!(indifference(&g, 0, 5), Err(GraphError::PointOutOfRange { point: 5, n: 3 }));
        assert_eq!(indifference(&g, 0, 2), Ok(None));
        assert_eq!(marked_isomorphic(&g, 0b1000, 0, 0b001, 0), Err(GraphError::BadPointSet));
        assert_eq!(marked_isomorphic(&g, 0b010, 0, 0b001, 0), Err(GraphError::BadPointSet));
        assert_eq!(marked_isomorphic(&g, 0b001, 5, 0b001, 0), Err(GraphError::PointOutOfRange { point: 5, n: 3 }));
        assert_eq!(mask_of_relabelled(&g, &[0, 0, 1]), Err(GraphError::NotAPermutation));
        assert_eq!(mask_of_relabelled(&g, &[0, 1]), Err(GraphError::NotAPermutation));
        assert_eq!(mask_of_relabelled(&g, &[0, 1, 5]), Err(GraphError::NotAPermutation));
        assert_eq!(g.row(3), Err(GraphError::PointOutOfRange { point: 3, n: 3 }));
        assert_eq!(g.row(1), Ok(0b101));
        assert_eq!(census(1, 1).unwrap_err(), GraphError::TooFewPoints(1));
        assert_eq!(census(12, 1).unwrap_err(), GraphError::TooManyPoints(12));
        assert_eq!(render_leibniz_report(7), Err(GraphError::ReportRange(7)));
        assert_eq!(render_leibniz_report(1), Err(GraphError::ReportRange(1)));
        assert!(!format!("{}", GraphError::Overflow).is_empty());
    }

    #[test]
    fn census_refuses_large_n_without_an_allowance() {
        assert_eq!(
            census(9, 1).unwrap_err(),
            GraphError::TooLarge { n: 9, masks: 1 << 36, allowance: DEFAULT_MASK_ALLOWANCE }
        );
        assert!(matches!(
            census_with_allowance(4, 1, 63),
            Err(GraphError::TooLarge { n: 4, masks: 64, allowance: 63 })
        ));
        assert!(census_with_allowance(4, 1, 64).is_ok());
        assert!(matches!(render_census_report(9, 1), Err(GraphError::TooLarge { .. })));
    }

    #[test]
    fn thread_count_is_capped_and_results_do_not_depend_on_it() {
        let one = census(5, 1).unwrap();
        assert_eq!(census(5, 0).unwrap(), one);
        assert_eq!(census(5, 1000).unwrap(), one);
        assert_eq!(census(2, 64).unwrap().connected, 1);
    }

    #[test]
    fn spawn_failure_is_a_typed_error() {
        assert_eq!(
            census_inner(5, 2, DEFAULT_MASK_ALLOWANCE, Some(0)).unwrap_err(),
            GraphError::SpawnFailed
        );
        assert_eq!(
            census_inner(5, 1, DEFAULT_MASK_ALLOWANCE, Some(0)).unwrap_err(),
            GraphError::SpawnFailed
        );
    }

    #[test]
    fn huge_radius_is_clamped() {
        let g = from_edges(4, &[(0, 1), (1, 2), (2, 3)]);
        assert_eq!(within_radius(&g, 0, usize::MAX).unwrap(), 0b1111);
        assert_eq!(within_radius(&g, 0, 3).unwrap(), 0b1111);
    }

    #[test]
    fn enumerate_range_rejects_bad_ranges() {
        assert_eq!(enumerate_range(3, 0, 9).unwrap_err(), GraphError::MaskTooLarge);
        assert_eq!(enumerate_range(1, 0, 1).unwrap_err(), GraphError::TooFewPoints(1));
    }

    /// The equivalence of TFQ-2640 is checked, not assumed, on every connected labelled graph.
    #[test]
    fn leibnizian_iff_trivial_automorphisms_up_to_five() {
        let connected_labelled = [1u64, 4, 38, 728]; // OEIS A001187 (Supplied)
        for n in 2..=5usize {
            let c = census(n, 2).unwrap();
            assert!(c.disagreements.is_empty(), "n={n} {:?}", c.disagreements);
            assert_eq!(c.connected, connected_labelled[n - 2], "n={n}");
            assert_eq!(c.leibnizian, 0, "n={n}");
            assert_eq!(c.trivial_aut, 0, "n={n}");
            assert!(c.max_variety.is_none());
        }
    }

    #[test]
    fn six_points_matches_the_record() {
        let c = census(6, 4).unwrap();
        assert!(c.disagreements.is_empty());
        assert_eq!(c.connected, 26704);
        assert_eq!(c.leibnizian, 5760);
        assert_eq!(c.trivial_aut, 5760);
        assert_eq!(c.orbit_count, 8);
        assert_eq!(c.orbit_remainder, 0);
        assert_eq!(c.canonical_count, 8);
        assert_eq!(c.max_variety, Some(rat(6, 1)));
        let expected: BTreeMap<BigRational, u64> =
            [(rat(4, 1), 1), (rat(5, 1), 6), (rat(6, 1), 1)].into_iter().collect();
        assert_eq!(c.variety_multiset, expected);
    }

    /// At six points the variety V' takes the values 4 once, 5 six times and 6 once over the
    /// eight unlabelled connected Leibnizian graphs, so the maximum 6 is attained by one class.
    #[test]
    fn six_points_variety_distribution_has_a_unique_maximizer() {
        let c = census(6, 4).unwrap();
        let expected: BTreeMap<BigRational, u64> =
            [(rat(4, 1), 1), (rat(5, 1), 6), (rat(6, 1), 1)].into_iter().collect();
        assert_eq!(c.variety_multiset, expected);
        assert_eq!(c.variety_multiset.values().sum::<u64>(), 8);
        assert_eq!(c.canonical_count, 8);
        let max = c.variety_multiset.keys().next_back().unwrap().clone();
        assert_eq!(max, rat(6, 1));
        assert_eq!(c.max_variety, Some(max.clone()));
        assert_eq!(c.variety_multiset[&max], 1);
    }

    /// The text equals the stdout of the independent Python check (verified once with
    /// `python3 -I`; the file is the committed expectation).
    #[test]
    fn leibniz_report_matches_the_python_output() {
        let text = render_leibniz_report(6).unwrap();
        if std::env::var("WRITE_EVIDENCE").is_ok() {
            std::fs::write(evidence_path("n6_output.txt"), &text).unwrap();
        }
        assert_eq!(text, N6_TEXT);
        assert!(text.ends_with("PASS\n"));
    }

    #[test]
    #[ignore = "N = 7, about 20 s in release; run with --release -- --ignored"]
    fn seven_points_pinned() {
        let c = census(7, 4).unwrap();
        assert_eq!(c.labelled, 2_097_152);
        assert_eq!(c.connected, 1_866_256);
        assert_eq!(c.leibnizian, 725_760);
        assert_eq!(c.trivial_aut, 725_760);
        assert!(c.disagreements.is_empty());
        assert_eq!(c.orbit_count, 144);
        assert_eq!(c.orbit_remainder, 0);
        assert_eq!(c.canonical_count, 144);
        assert_eq!(c.max_variety, Some(rat(7, 1)));
        let expected: BTreeMap<BigRational, u64> = [
            (rat(19, 6), 1),
            (rat(11, 3), 2),
            (rat(4, 1), 4),
            (rat(9, 2), 7),
            (rat(5, 1), 29),
            (rat(11, 2), 14),
            (rat(6, 1), 62),
            (rat(7, 1), 25),
        ]
        .into_iter()
        .collect();
        assert_eq!(c.variety_multiset, expected);
        let text = render_census_report(7, 4).unwrap();
        if std::env::var("WRITE_EVIDENCE").is_ok() {
            std::fs::write(evidence_path("n7_output.txt"), &text).unwrap();
        }
        assert_eq!(text, N7_TEXT);
    }
}
