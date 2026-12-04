//! DER-11030. Linear pieces of the least L1 repair cost.
//!
//! Lean module mirrored: `WitnessedDifference.RepairPieces`
//! (`fm/lean/Math/WitnessedDifference/RepairPieces.lean`): `dot`, `sumAbs`, `signs`, `signOf`,
//! `sumAbs_is_max_of_sign_pieces`, `sign_piece_needed`, `tern`, `net`, `conserved`, `pieces`, and
//! the fixture counts `tri_pieces`, `theta_pieces`, `diamond_pieces`, `eight_pieces`, `k4_pieces`.
//!
//! Legacy source: new, no legacy Rust source. The statement comes from the Omega Engine
//! synthesis of 2026-11-16 (document 02, section 4.2, there called G3).
//!
//! Difference from the Lean module: Lean lists the cycles of each fixture by hand and asks that
//! the zero edges contain none of them. `pieces` here decides "the zero edges contain no cycle"
//! for any edge list by merging endpoints, so it does not depend on a cycle list.
//!
//! Minimum (task, comparison class, cost measure). Task: repair an integer edge load by a vertex
//! potential. Comparison class: every integer potential; `least_cost` searches the potentials
//! with first entry 0 and the others within the sum of absolute loads, which holds an optimum
//! whenever some optimum vanishes on a spanning forest. Cost measure: the sum of absolute
//! residuals with unit weights. The test compares that least cost with the largest piece value.
//!
//! A mechanised mirror on finite instances, not a proof.

/// A directed multigraph on vertices `0..n`: edges `(tail, head)`; loops and parallel edges allowed.
#[derive(Clone, Debug)]
pub struct Graph {
    pub n: usize,
    pub edges: Vec<(usize, usize)>,
}

/// Lean `dot`.
pub fn dot(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// Lean `sumAbs`.
pub fn sum_abs(h: &[i64]) -> i64 {
    h.iter().map(|x| x.abs()).sum()
}

/// Lean `tern` when `values` is `[-1, 0, 1]`, Lean `signs` when it is `[1, -1]`.
pub fn words(values: &[i64], k: usize) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..k {
        let mut next = Vec::with_capacity(out.len() * values.len());
        for w in &out {
            for v in values {
                let mut x = w.clone();
                x.push(*v);
                next.push(x);
            }
        }
        out = next;
    }
    out
}

/// Lean `conserved`: net flow zero at every vertex.
pub fn conserved(g: &Graph, y: &[i64]) -> bool {
    let mut net = vec![0i64; g.n];
    for (&(a, b), &x) in g.edges.iter().zip(y) {
        net[a] -= x;
        net[b] += x;
    }
    net.iter().all(|x| *x == 0)
}

/// The edges on which `y` is zero contain no cycle (a loop and a pair of parallel edges count).
pub fn zero_edges_acyclic(g: &Graph, y: &[i64]) -> bool {
    let mut parent: Vec<usize> = (0..g.n).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    for (&(a, b), &x) in g.edges.iter().zip(y) {
        if x != 0 {
            continue;
        }
        let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
        if ra == rb {
            return false;
        }
        parent[ra] = rb;
    }
    true
}

/// Lean `pieces`: conserved labellings in `{-1, 0, 1}` whose zero edges contain no cycle.
pub fn pieces(g: &Graph) -> Vec<Vec<i64>> {
    words(&[-1, 0, 1], g.edges.len()).into_iter().filter(|y| conserved(g, y) && zero_edges_acyclic(g, y)).collect()
}

/// Largest piece value on the load `w`.
pub fn max_piece(ps: &[Vec<i64>], w: &[i64]) -> Option<i64> {
    ps.iter().map(|y| dot(y, w)).max()
}

/// Least sum of absolute residuals over potentials with first entry 0 and the others in
/// `-bound..=bound`, where `bound` is the sum of absolute loads.
pub fn least_cost(g: &Graph, w: &[i64]) -> Result<i64, &'static str> {
    if w.len() != g.edges.len() || g.n == 0 {
        return Err("load length mismatch or empty graph refused");
    }
    let bound = sum_abs(w);
    let span = (2 * bound + 1) as usize;
    let free = g.n - 1;
    let total = span.checked_pow(free as u32).ok_or("search box too large refused")?;
    if total > 50_000_000 {
        return Err("search box too large refused");
    }
    let mut best = i64::MAX;
    let mut u = vec![0i64; g.n];
    for mut code in 0..total {
        for v in 1..g.n {
            u[v] = (code % span) as i64 - bound;
            code /= span;
        }
        let c: i64 = g.edges.iter().zip(w).map(|(&(a, b), &x)| (x - (u[b] - u[a])).abs()).sum();
        best = best.min(c);
    }
    Ok(best)
}

/// A cycle of length `k` on fresh vertices `base, .., base + k - 1`, starting at `first`.
fn cycle_edges(first: usize, base: usize, k: usize) -> Vec<(usize, usize)> {
    let v = |i: usize| if i == 0 { first } else { base + i - 1 };
    (0..k).map(|i| (v(i), v((i + 1) % k))).collect()
}

/// `count` cycles of length `len` that all pass through vertex 0 and share nothing else.
pub fn bouquet(count: usize, len: usize) -> Graph {
    let mut edges = Vec::new();
    for c in 0..count {
        edges.extend(cycle_edges(0, 1 + c * (len - 1), len));
    }
    Graph { n: 1 + count * (len - 1), edges }
}

pub fn complete(n: usize) -> Graph {
    let mut edges = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            edges.push((a, b));
        }
    }
    Graph { n, edges }
}

/// Lean fixtures, with the same edge order.
pub fn triangle() -> Graph {
    Graph { n: 3, edges: vec![(0, 1), (1, 2), (2, 0)] }
}
pub fn theta() -> Graph {
    Graph { n: 2, edges: vec![(0, 1), (0, 1), (0, 1)] }
}
pub fn diamond() -> Graph {
    Graph { n: 4, edges: vec![(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)] }
}
pub fn figure_eight() -> Graph {
    Graph { n: 5, edges: vec![(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)] }
}

/// The diamond with a triangle hung on vertex 2.
pub fn diamond_with_pendant_triangle() -> Graph {
    let mut g = diamond();
    g.edges.extend([(2, 4), (4, 5), (5, 2)]);
    g.n = 6;
    g
}

/// A 4-cycle with a hub joined to each rim vertex.
pub fn wheel4() -> Graph {
    Graph { n: 5, edges: vec![(1, 2), (2, 3), (3, 4), (4, 1), (0, 1), (0, 2), (0, 3), (0, 4)] }
}

/// Two triangles joined by three rungs.
pub fn prism() -> Graph {
    Graph { n: 6, edges: vec![(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)] }
}

pub fn k33() -> Graph {
    let mut edges = Vec::new();
    for a in 0..3 {
        for b in 3..6 {
            edges.push((a, b));
        }
    }
    Graph { n: 6, edges }
}
