//! Named test complexes with known homology. The expected Betti numbers below
//! were computed independently (exact Python `Fraction` and mod-p elimination,
//! 2026-11-11) and agree with the textbook values for these spaces.

/// Boundary of the tetrahedron: S^2. Betti over Q and GF(2): `[1, 0, 1]`.
pub fn sphere_s2() -> Vec<Vec<u32>> {
    vec![vec![0, 1, 2], vec![0, 1, 3], vec![0, 2, 3], vec![1, 2, 3]]
}

/// 3x3 grid torus, 9 vertices, 18 triangles. Betti over Q and GF(2): `[1, 2, 1]`.
pub fn torus_3x3() -> Vec<Vec<u32>> {
    grid_surface(3, 3, false)
}

/// 4x4 grid Klein bottle, 16 vertices, 32 triangles.
/// Betti over Q: `[1, 1, 0]`; over GF(2): `[1, 2, 1]` (H_1(Z) = Z + Z/2).
pub fn klein_4x4() -> Vec<Vec<u32>> {
    grid_surface(4, 4, true)
}

/// Six-vertex real projective plane (hemi-icosahedron), 10 triangles.
/// Betti over Q: `[1, 0, 0]`; over GF(2): `[1, 1, 1]` (H_1(Z) = Z/2).
pub fn rp2_six_vertex() -> Vec<Vec<u32>> {
    vec![
        vec![0, 1, 2],
        vec![0, 2, 3],
        vec![0, 3, 4],
        vec![0, 4, 5],
        vec![0, 1, 5],
        vec![1, 2, 4],
        vec![2, 3, 5],
        vec![1, 3, 4],
        vec![2, 4, 5],
        vec![1, 3, 5],
    ]
}

/// Grid of `n x m` squares, each split into two triangles, with opposite sides
/// identified; `twist` reverses the first coordinate across the second seam.
fn grid_surface(n: u32, m: u32, twist: bool) -> Vec<Vec<u32>> {
    let v = |a: i64, b: i64| -> u32 {
        let (mut a, mut b) = (a, b);
        if b >= i64::from(m) {
            b -= i64::from(m);
            if twist {
                a = -a;
            }
        }
        (a.rem_euclid(i64::from(n)) * i64::from(m) + b) as u32
    };
    let mut out = Vec::new();
    for i in 0..i64::from(n) {
        for j in 0..i64::from(m) {
            out.push(vec![v(i, j), v(i + 1, j), v(i + 1, j + 1)]);
            out.push(vec![v(i, j), v(i, j + 1), v(i + 1, j + 1)]);
        }
    }
    out
}

/// Faces-before-cofaces filtration of the closure of `facets`, by dimension then lexicographic order.
pub fn dimension_filtration(facets: &[Vec<u32>]) -> Result<Vec<Vec<u32>>, crate::error::AtpuError> {
    let cx = crate::complex::SimplicialComplex::from_facets(facets, usize::MAX)?;
    Ok(cx.by_dim.into_iter().flatten().collect())
}

/// 64-bit LCG (Knuth MMIX constants). Integer-only, deterministic across platforms.
pub struct Lcg(pub u64);
impl Lcg {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

/// Facets of the flag complex of `G(n, permille/1000)` truncated at dimension `max_dim`:
/// every clique of size up to `max_dim + 1`, listed as a facet (closure removes repeats).
/// [`random_flag_facets`] under a budget: refuses before the `n x n` adjacency
/// matrix is built if it exceeds `max_dense_entries`, and stops as soon as the
/// clique list would exceed `max_cells`. For untrusted or large sizes.
pub fn random_flag_facets_bounded(
    n: u32,
    permille: u32,
    seed: u64,
    max_dim: usize,
    budget: &crate::vm::AtpuBudget,
) -> Result<Vec<Vec<u32>>, crate::error::AtpuError> {
    let exhausted =
        |resource: &str, limit: u64, required: u128| crate::error::AtpuError::BudgetExhausted {
            resource: resource.into(),
            limit,
            required: u64::try_from(required).unwrap_or(u64::MAX),
        };
    let nn = u128::from(n) * u128::from(n);
    if nn > u128::from(budget.max_dense_entries) {
        return Err(exhausted("adjacency_entries", budget.max_dense_entries, nn));
    }
    let max_cells = budget.max_cells as u128;
    if u128::from(n) > max_cells {
        return Err(exhausted("cells", budget.max_cells as u64, u128::from(n)));
    }
    let mut rng = Lcg(seed);
    let mut adj = vec![vec![false; n as usize]; n as usize];
    let mut facets: Vec<Vec<u32>> = (0..n).map(|v| vec![v]).collect();
    for i in 0..n {
        for j in (i + 1)..n {
            if rng.next_u64() % 1000 < u64::from(permille) {
                adj[i as usize][j as usize] = true;
                adj[j as usize][i as usize] = true;
            }
        }
    }
    let mut layer: Vec<Vec<u32>> = facets.clone();
    // A clique on n vertices has dimension at most n - 1, and once a layer is
    // empty every later one is: stop at whichever comes first.
    for _ in 0..max_dim.min((n as usize).saturating_sub(1)) {
        if layer.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for c in &layer {
            let last = *c.last().unwrap_or(&0);
            for v in (last + 1)..n {
                if c.iter().all(|&u| adj[u as usize][v as usize]) {
                    if (facets.len() + next.len()) as u128 >= max_cells {
                        return Err(exhausted("cells", budget.max_cells as u64, max_cells + 1));
                    }
                    let mut d = c.clone();
                    d.push(v);
                    next.push(d);
                }
            }
        }
        facets.extend(next.iter().cloned());
        layer = next;
    }
    Ok(facets)
}

/// Unbounded generator for small, trusted test sizes. Same output as
/// [`random_flag_facets_bounded`] when that one succeeds.
pub fn random_flag_facets(n: u32, permille: u32, seed: u64, max_dim: usize) -> Vec<Vec<u32>> {
    let mut rng = Lcg(seed);
    let mut adj = vec![vec![false; n as usize]; n as usize];
    let mut facets: Vec<Vec<u32>> = (0..n).map(|v| vec![v]).collect();
    for i in 0..n {
        for j in (i + 1)..n {
            if rng.next_u64() % 1000 < u64::from(permille) {
                adj[i as usize][j as usize] = true;
                adj[j as usize][i as usize] = true;
            }
        }
    }
    // Extend cliques one vertex at a time, keeping vertices increasing.
    let mut layer: Vec<Vec<u32>> = facets.clone();
    // A clique on n vertices has dimension at most n - 1, and once a layer is
    // empty every later one is: stop at whichever comes first.
    for _ in 0..max_dim.min((n as usize).saturating_sub(1)) {
        if layer.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for c in &layer {
            let last = *c.last().unwrap_or(&0);
            for v in (last + 1)..n {
                if c.iter().all(|&u| adj[u as usize][v as usize]) {
                    let mut d = c.clone();
                    d.push(v);
                    next.push(d);
                }
            }
        }
        facets.extend(next.iter().cloned());
        layer = next;
    }
    facets
}
