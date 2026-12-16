// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044_1__lattice.rs bytes=11525 sha256=3e2e1899bcc16c53f29a121b1f28219deae720ba92de4070033e3349f5fdb870
//! # L044_1 — Lattice Module
//! status: Coal
//! Interim: Lattice as Z-module with basis for cryptographic applications.
//! Bridges L044 (tensor) to L092 (crypto) via L028 (cohomology).
//! Tower: down -> l044 (tensor), l037 (number theory)
//! up -> l092 (modern crypto), l028 (homological algebra)
//!
//! ## Mathematical Foundation
//!
//! A lattice L in R^n is the Z-linear span of a basis B = {b_1, ..., b_m}:
//!   L = { sum_i z_i * b_i : z_i in Z }
//!
//! The lattice has two key invariants:
//! - Gram matrix: G_{ij} = <b_i, b_j> (inner products)
//! - Determinant: det(L) = sqrt(det(G)) (volume of fundamental domain)
//!
//! For post-quantum security, we compute the quantum homological obstruction
//! h(L) by converting the lattice to a simplicial complex and computing
//! its Betti numbers via L028.

/// A lattice L = Z^m embedded in R^n with basis B (columns of matrix).
#[derive(Debug, Clone)]
pub struct Lattice {
    /// Ambient dimension (R^n).
    pub ambient_dim: usize,
    /// Lattice rank (number of basis vectors).
    pub rank: usize,
    /// Basis vectors (each is a Vec<i64> of length ambient_dim).
    pub basis: Vec<Vec<i64>>,
}

impl Lattice {
    /// Create lattice from basis vectors.
    pub fn from_basis(basis: Vec<Vec<i64>>) -> Self {
        let ambient_dim = basis.first().map(|v| v.len()).unwrap_or(0);
        let rank = basis.len();
        Self {
            ambient_dim,
            rank,
            basis,
        }
    }

    /// Create standard integer lattice Z^n.
    pub fn integer_lattice(n: usize) -> Self {
        let basis: Vec<Vec<i64>> = (0..n)
            .map(|i| {
                let mut v = vec![0i64; n];
                v[i] = 1;
                v
            })
            .collect();
        Self::from_basis(basis)
    }

    /// Gram matrix: G_{ij} = <b_i, b_j>.
    pub fn gram_matrix(&self) -> Vec<Vec<i64>> {
        let n = self.rank;
        let mut g = vec![vec![0i64; n]; n];
        for i in 0..n {
            for j in 0..n {
                g[i][j] = self.basis[i]
                    .iter()
                    .zip(&self.basis[j])
                    .map(|(&a, &b)| a * b)
                    .sum();
            }
        }
        g
    }

    /// Determinant of Gram matrix (for small matrices).
    /// det(L) = sqrt(det(G)) but we return det(G) to stay in integers.
    pub fn gram_determinant(&self) -> i64 {
        let g = self.gram_matrix();
        match self.rank {
            0 => 1,
            1 => g[0][0],
            2 => g[0][0] * g[1][1] - g[0][1] * g[1][0],
            3 => {
                // Sarrus rule for 3x3
                g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
                    - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
                    + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])
            }
            _ => {
                // TODO: general LU decomposition
                // For now, return 1 (non-degenerate assumption)
                1
            }
        }
    }

    /// Squared norm of the i-th basis vector.
    pub fn basis_norm_sq(&self, i: usize) -> i64 {
        self.basis[i].iter().map(|&x| x * x).sum()
    }

    /// Inner product of i-th and j-th basis vectors.
    pub fn inner_product(&self, i: usize, j: usize) -> i64 {
        self.basis[i]
            .iter()
            .zip(&self.basis[j])
            .map(|(&a, &b)| a * b)
            .sum()
    }

    /// Cosine of angle between basis vectors i and j.
    pub fn cosine_angle(&self, i: usize, j: usize) -> f64 {
        let dot = self.inner_product(i, j) as f64;
        let norm_i = (self.basis_norm_sq(i) as f64).sqrt();
        let norm_j = (self.basis_norm_sq(j) as f64).sqrt();
        if norm_i == 0.0 || norm_j == 0.0 {
            0.0
        } else {
            dot / (norm_i * norm_j)
        }
    }

    /// Convert lattice to simplicial complex for homology computation.
    ///
    /// Vertices = basis vectors (indices 0..rank).
    /// Edges = pairs with |cos(angle)| > threshold (geometrically close).
    /// Higher simplices = cliques in the edge graph.
    ///
    /// Returns: (0-simplices, 1-simplices, 2-simplices, ...)
    pub fn to_simplicial_complex(&self, threshold: f64) -> Vec<Vec<Vec<usize>>> {
        let n = self.rank;
        if n == 0 {
            return vec![];
        }

        // 0-simplices: vertices
        let vertices: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();

        // 1-simplices: edges where |cos| > threshold
        let mut edges: Vec<Vec<usize>> = Vec::new();
        let mut adj = vec![vec![false; n]; n];

        for i in 0..n {
            for j in (i + 1)..n {
                if self.cosine_angle(i, j).abs() > threshold {
                    edges.push(vec![i, j]);
                    adj[i][j] = true;
                    adj[j][i] = true;
                }
            }
        }

        // 2-simplices: triangles (cliques of size 3)
        let mut triangles: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if adj[i][k] && adj[j][k] {
                        triangles.push(vec![i, j, k]);
                    }
                }
            }
        }

        // 3-simplices: tetrahedra (cliques of size 4)
        let mut tetrahedra: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if !adj[i][k] || !adj[j][k] {
                        continue;
                    }
                    for l in (k + 1)..n {
                        if adj[i][l] && adj[j][l] && adj[k][l] {
                            tetrahedra.push(vec![i, j, k, l]);
                        }
                    }
                }
            }
        }

        // 4-simplices: 5-cliques (needed for h >= 4)
        let mut pentatopes: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if !adj[i][k] || !adj[j][k] {
                        continue;
                    }
                    for l in (k + 1)..n {
                        if !adj[i][l] || !adj[j][l] || !adj[k][l] {
                            continue;
                        }
                        for m in (l + 1)..n {
                            if adj[i][m] && adj[j][m] && adj[k][m] && adj[l][m] {
                                pentatopes.push(vec![i, j, k, l, m]);
                            }
                        }
                    }
                }
            }
        }

        vec![vertices, edges, triangles, tetrahedra, pentatopes]
    }
}

/// Minkowski's first theorem bound: shortest vector satisfies
/// ||v|| <= sqrt(n) * det(L)^{1/n} for full-rank lattice.
pub fn minkowski_bound(lattice: &Lattice) -> f64 {
    let n = lattice.rank as f64;
    if n == 0.0 {
        return 0.0;
    }
    let det = lattice.gram_determinant().abs() as f64;
    // det(G) = det(L)^2, so det(L) = sqrt(det(G))
    let det_l = det.sqrt();
    n.sqrt() * det_l.powf(1.0 / n)
}

/// Hermite constant gamma_n: lambda_1(L)^2 <= gamma_n * det(L)^{2/n}.
/// Known values for n <= 8.
pub fn hermite_constant(n: usize) -> f64 {
    match n {
        1 => 1.0,
        2 => 2.0 / 3.0_f64.sqrt(),    // 2/sqrt(3)
        3 => 2.0_f64.powf(1.0 / 3.0), // 2^{1/3}
        4 => 2.0_f64.sqrt(),          // sqrt(2)
        5 => 8.0_f64.powf(1.0 / 5.0), // 8^{1/5}
        6 => (64.0 / 3.0_f64).powf(1.0 / 6.0),
        7 => 64.0_f64.powf(1.0 / 7.0),
        8 => 2.0,               // E8 lattice achieves this
        _ => (n as f64).sqrt(), // asymptotic upper bound
    }
}

/// LWE lattice construction: given A in Z_q^{m x n}, the q-ary lattice is
/// L(A) = { y in Z^m : y = As mod q for some s in Z^n }
#[derive(Debug, Clone)]
pub struct LweLattice {
    /// Matrix A (m rows, n columns)
    pub a: Vec<Vec<i64>>,
    /// Modulus q
    pub q: i64,
}

impl LweLattice {
    pub fn new(a: Vec<Vec<i64>>, q: i64) -> Self {
        Self { a, q }
    }

    /// Dimension of the lattice (m).
    pub fn dimension(&self) -> usize {
        self.a.len()
    }

    /// Rank of the secret (n).
    pub fn secret_dimension(&self) -> usize {
        self.a.first().map(|row| row.len()).unwrap_or(0)
    }

    /// Convert to standard lattice representation (simplified).
    /// The full q-ary lattice is L(A) + qZ^m.
    pub fn to_lattice(&self) -> Lattice {
        // For simplicity, return the identity lattice scaled by q
        // A full implementation would compute the kernel of (A | -qI)
        let m = self.dimension();
        let mut basis = Vec::new();
        for i in 0..m {
            let mut v = vec![0i64; m];
            v[i] = self.q;
            basis.push(v);
        }
        Lattice::from_basis(basis)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_integer_lattice() {
        let l = Lattice::integer_lattice(3);
        assert_eq!(l.rank, 3);
        assert_eq!(l.ambient_dim, 3);
        let g = l.gram_matrix();
        assert_eq!(g, vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]]);
    }

    #[test]
    fn test_gram_matrix() {
        let l = Lattice::from_basis(vec![vec![1, 0], vec![1, 1]]);
        let g = l.gram_matrix();
        assert_eq!(g[0][0], 1); // <b0, b0> = 1
        assert_eq!(g[0][1], 1); // <b0, b1> = 1
        assert_eq!(g[1][1], 2); // <b1, b1> = 2
    }

    #[test]
    fn test_gram_determinant() {
        let l = Lattice::from_basis(vec![vec![1, 0], vec![0, 1]]);
        assert_eq!(l.gram_determinant(), 1);

        let l2 = Lattice::from_basis(vec![vec![2, 0], vec![0, 2]]);
        assert_eq!(l2.gram_determinant(), 16); // det(G) = 4*4 = 16
    }

    #[test]
    fn test_simplicial_complex() {
        // Orthogonal basis: no edges (cos = 0)
        let l = Lattice::integer_lattice(3);
        let sc = l.to_simplicial_complex(0.5);
        assert_eq!(sc[0].len(), 3); // 3 vertices
        assert_eq!(sc[1].len(), 0); // 0 edges (orthogonal)
    }

    #[test]
    fn test_simplicial_complex_connected() {
        // Non-orthogonal basis: should have edges
        let l = Lattice::from_basis(vec![vec![1, 0, 0], vec![1, 1, 0], vec![1, 1, 1]]);
        let sc = l.to_simplicial_complex(0.3);
        assert!(sc[1].len() > 0, "Non-orthogonal basis should have edges");
    }

    #[test]
    fn test_minkowski_bound() {
        let l = Lattice::integer_lattice(2);
        let bound = minkowski_bound(&l);
        // For Z^2: det(G) = 1, so bound = sqrt(2) * 1^{1/2} = sqrt(2)
        assert!((bound - 2.0_f64.sqrt()).abs() < 0.01);
    }

    #[test]
    fn test_lwe_lattice() {
        let a = vec![vec![1, 2], vec![3, 4], vec![5, 6]];
        let lwe = LweLattice::new(a, 7);
        assert_eq!(lwe.dimension(), 3);
        assert_eq!(lwe.secret_dimension(), 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044_1__lattice.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lattice.rs bytes=8322 sha256=f684ff50de70e5c8820238009e504cb786ab9c90c1569990ca252b6c9b40d9b6

#[derive(Debug, Clone)]
pub struct Lattice {
    pub ambient_dim: usize,
    pub rank: usize,
    pub basis: Vec<Vec<i64>>,
}

impl Lattice {
    pub fn from_basis(basis: Vec<Vec<i64>>) -> Self {
        let ambient_dim = basis.first().map(|v| v.len()).unwrap_or(0);
        let rank = basis.len();
        Self {
            ambient_dim,
            rank,
            basis,
        }
    }

    pub fn integer_lattice(n: usize) -> Self {
        let basis: Vec<Vec<i64>> = (0..n)
            .map(|i| {
                let mut v = vec![0i64; n];
                v[i] = 1;
                v
            })
            .collect();
        Self::from_basis(basis)
    }

    pub fn gram_matrix(&self) -> Vec<Vec<i64>> {
        let n = self.rank;
        let mut g = vec![vec![0i64; n]; n];
        for i in 0..n {
            for j in 0..n {
                g[i][j] = self.basis[i]
                    .iter()
                    .zip(&self.basis[j])
                    .map(|(&a, &b)| a * b)
                    .sum();
            }
        }
        g
    }

    pub fn gram_determinant(&self) -> i64 {
        let g = self.gram_matrix();
        match self.rank {
            0 => 1,
            1 => g[0][0],
            2 => g[0][0] * g[1][1] - g[0][1] * g[1][0],
            3 => {
                g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
                    - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
                    + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])
            }
            _ => {
                1
            }
        }
    }

    pub fn basis_norm_sq(&self, i: usize) -> i64 {
        self.basis[i].iter().map(|&x| x * x).sum()
    }

    pub fn inner_product(&self, i: usize, j: usize) -> i64 {
        self.basis[i]
            .iter()
            .zip(&self.basis[j])
            .map(|(&a, &b)| a * b)
            .sum()
    }

    pub fn cosine_angle(&self, i: usize, j: usize) -> f64 {
        let dot = self.inner_product(i, j) as f64;
        let norm_i = (self.basis_norm_sq(i) as f64).sqrt();
        let norm_j = (self.basis_norm_sq(j) as f64).sqrt();
        if norm_i == 0.0 || norm_j == 0.0 {
            0.0
        } else {
            dot / (norm_i * norm_j)
        }
    }

    pub fn to_simplicial_complex(&self, threshold: f64) -> Vec<Vec<Vec<usize>>> {
        let n = self.rank;
        if n == 0 {
            return vec![];
        }

        let vertices: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();

        let mut edges: Vec<Vec<usize>> = Vec::new();
        let mut adj = vec![vec![false; n]; n];

        for i in 0..n {
            for j in (i + 1)..n {
                if self.cosine_angle(i, j).abs() > threshold {
                    edges.push(vec![i, j]);
                    adj[i][j] = true;
                    adj[j][i] = true;
                }
            }
        }

        let mut triangles: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if adj[i][k] && adj[j][k] {
                        triangles.push(vec![i, j, k]);
                    }
                }
            }
        }

        let mut tetrahedra: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if !adj[i][k] || !adj[j][k] {
                        continue;
                    }
                    for l in (k + 1)..n {
                        if adj[i][l] && adj[j][l] && adj[k][l] {
                            tetrahedra.push(vec![i, j, k, l]);
                        }
                    }
                }
            }
        }

        let mut pentatopes: Vec<Vec<usize>> = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !adj[i][j] {
                    continue;
                }
                for k in (j + 1)..n {
                    if !adj[i][k] || !adj[j][k] {
                        continue;
                    }
                    for l in (k + 1)..n {
                        if !adj[i][l] || !adj[j][l] || !adj[k][l] {
                            continue;
                        }
                        for m in (l + 1)..n {
                            if adj[i][m] && adj[j][m] && adj[k][m] && adj[l][m] {
                                pentatopes.push(vec![i, j, k, l, m]);
                            }
                        }
                    }
                }
            }
        }

        vec![vertices, edges, triangles, tetrahedra, pentatopes]
    }
}

pub fn minkowski_bound(lattice: &Lattice) -> f64 {
    let n = lattice.rank as f64;
    if n == 0.0 {
        return 0.0;
    }
    let det = lattice.gram_determinant().abs() as f64;
    let det_l = det.sqrt();
    n.sqrt() * det_l.powf(1.0 / n)
}

pub fn hermite_constant(n: usize) -> f64 {
    match n {
        1 => 1.0,
        2 => 2.0 / 3.0_f64.sqrt(),    // 2/sqrt(3)
        3 => 2.0_f64.powf(1.0 / 3.0), // 2^{1/3}
        4 => 2.0_f64.sqrt(),          // sqrt(2)
        5 => 8.0_f64.powf(1.0 / 5.0), // 8^{1/5}
        6 => (64.0 / 3.0_f64).powf(1.0 / 6.0),
        7 => 64.0_f64.powf(1.0 / 7.0),
        8 => 2.0,               // E8 lattice achieves this
        _ => (n as f64).sqrt(), // asymptotic upper bound
    }
}

#[derive(Debug, Clone)]
pub struct LweLattice {
    pub a: Vec<Vec<i64>>,
    pub q: i64,
}

impl LweLattice {
    pub fn new(a: Vec<Vec<i64>>, q: i64) -> Self {
        Self { a, q }
    }

    pub fn dimension(&self) -> usize {
        self.a.len()
    }

    pub fn secret_dimension(&self) -> usize {
        self.a.first().map(|row| row.len()).unwrap_or(0)
    }

    pub fn to_lattice(&self) -> Lattice {
        let m = self.dimension();
        let mut basis = Vec::new();
        for i in 0..m {
            let mut v = vec![0i64; m];
            v[i] = self.q;
            basis.push(v);
        }
        Lattice::from_basis(basis)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_integer_lattice() {
        let l = Lattice::integer_lattice(3);
        assert_eq!(l.rank, 3);
        assert_eq!(l.ambient_dim, 3);
        let g = l.gram_matrix();
        assert_eq!(g, vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]]);
    }

    #[test]
    fn test_gram_matrix() {
        let l = Lattice::from_basis(vec![vec![1, 0], vec![1, 1]]);
        let g = l.gram_matrix();
        assert_eq!(g[0][0], 1); // <b0, b0> = 1
        assert_eq!(g[0][1], 1); // <b0, b1> = 1
        assert_eq!(g[1][1], 2); // <b1, b1> = 2
    }

    #[test]
    fn test_gram_determinant() {
        let l = Lattice::from_basis(vec![vec![1, 0], vec![0, 1]]);
        assert_eq!(l.gram_determinant(), 1);

        let l2 = Lattice::from_basis(vec![vec![2, 0], vec![0, 2]]);
        assert_eq!(l2.gram_determinant(), 16); // det(G) = 4*4 = 16
    }

    #[test]
    fn test_simplicial_complex() {
        let l = Lattice::integer_lattice(3);
        let sc = l.to_simplicial_complex(0.5);
        assert_eq!(sc[0].len(), 3); // 3 vertices
        assert_eq!(sc[1].len(), 0); // 0 edges (orthogonal)
    }

    #[test]
    fn test_simplicial_complex_connected() {
        let l = Lattice::from_basis(vec![vec![1, 0, 0], vec![1, 1, 0], vec![1, 1, 1]]);
        let sc = l.to_simplicial_complex(0.3);
        assert!(sc[1].len() > 0, "Non-orthogonal basis should have edges");
    }

    #[test]
    fn test_minkowski_bound() {
        let l = Lattice::integer_lattice(2);
        let bound = minkowski_bound(&l);
        assert!((bound - 2.0_f64.sqrt()).abs() < 0.01);
    }

    #[test]
    fn test_lwe_lattice() {
        let a = vec![vec![1, 2], vec![3, 4], vec![5, 6]];
        let lwe = LweLattice::new(a, 7);
        assert_eq!(lwe.dimension(), 3);
        assert_eq!(lwe.secret_dimension(), 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lattice.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__lattice.rs bytes=26 sha256=161dc83c969c58d76cbb20e4149e0c54f55b87957e5f460ab6c4cf07a124f504
// Stub file: lattice.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__lattice.rs
