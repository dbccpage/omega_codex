// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__factorization_complex.rs bytes=8170 sha256=85ea173460e8b54c9270ed8837476d4b2a19e28238fb0d9c446dbc23e897dca0
//! --- yaml
//! title: factorization_complex
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Simplicial Cohomology applied to RSA
//! substrate: Rust
//! ---
//! # L038_1 — RSA Factorization Homological Structure
//!
//! Computes the attack chain complex for RSA-style factorization problems.
//! The key result: h(RSA) = 1, meaning there is a single independent cycle
//! in the attack complex — the factorization path N -> (p, q).
//!
//! This low-dimensional topological structure (h=1) matches RSA's vulnerability:
//! any algorithm that finds the single factorization path breaks the scheme.
//! Contrast with AES (L033_2) where h=2 requires breaching two independent barriers.
//!
//! Tower bridges:
//!   down -> L038 (analytic number theory: zeta, primes)
//!   down -> L028 (coboundary engine: Betti numbers)
//!   up   -> L092 (modern cryptography: security assessment)

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

/// The RSA attack complex models the factorization problem as a simplicial complex.
///
/// Vertices (0-simplices): computational states
///   - v0: the RSA modulus N
///   - v1: first factor candidate p
///   - v2: second factor candidate q
///
/// Edges (1-simplices): factor-search transitions
///   - (v0, v1): searching for p from N
///   - (v0, v2): searching for q from N
///
/// The topology is a "V-shape" (wedge at N): two edges sharing one vertex.
/// beta_1 = |E| - |V| + components = 2 - 3 + 1 = 0 for a tree.
///
/// But the factorization CONSTRAINS p * q = N, creating a dependency cycle.
/// We model this by adding edge (v1, v2) representing the constraint p*q=N,
/// forming a triangle boundary WITHOUT the interior (no 2-simplex).
/// This gives beta_1 = 3 - 3 + 1 = 1: one independent cycle.
#[derive(Debug, Clone)]
pub struct RsaAttackComplex {
    /// 0-simplices: computational states {N, p, q}
    pub vertices: Vec<Simplex>,
    /// 1-simplices: attack transitions + constraint edge
    pub edges: Vec<Simplex>,
}

/// Classification of RSA-like factorization problems by homological dimension.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactorizationClass {
    /// h=0: trivially factorable (e.g., even N, small primes)
    Trivial,
    /// h=1: standard RSA — single factorization cycle
    SingleCycle,
}

/// Result of the homological analysis of a factorization problem.
#[derive(Debug, Clone)]
pub struct FactorizationAnalysis {
    /// First Betti number: number of independent cycles in the attack complex
    pub betti_1: usize,
    /// Classification based on h-value
    pub classification: FactorizationClass,
    /// The coboundary matrix delta^0: C^0 -> C^1
    pub delta_0_rank: usize,
    /// Number of vertices in the complex
    pub n_vertices: usize,
    /// Number of edges in the complex
    pub n_edges: usize,
}

impl RsaAttackComplex {
    /// Construct the standard RSA attack complex.
    ///
    /// Models N = p * q as a triangle boundary (3 vertices, 3 edges, 0 faces).
    /// The three edges represent:
    ///   (0,1): factor search N -> p
    ///   (0,2): factor search N -> q
    ///   (1,2): constraint p * q = N
    pub fn standard() -> Self {
        Self {
            vertices: vec![vec![0], vec![1], vec![2]],
            edges: vec![
                vec![0, 1], // N -> p: searching for first factor
                vec![0, 2], // N -> q: searching for second factor
                vec![1, 2], // p*q = N: the algebraic constraint
            ],
        }
    }

    /// Construct a multi-prime RSA complex for N = p1 * p2 * ... * pk.
    ///
    /// Vertex 0 = N, vertices 1..k = prime factors.
    /// Edges: (0, i) for each factor search, plus (i, j) for pairwise constraints.
    /// For k factors: |V| = k+1, |E| = k + k*(k-1)/2 = k*(k+1)/2
    /// beta_1 = |E| - |V| + 1 = k*(k+1)/2 - (k+1) + 1 = (k^2 - k)/2 = C(k,2)
    pub fn multi_prime(num_factors: usize) -> Self {
        let n_verts = num_factors + 1; // N + each factor
        let vertices: Vec<Simplex> = (0..n_verts).map(|i| vec![i]).collect();

        let mut edges = Vec::new();
        // Factor search edges: N -> p_i
        for i in 1..n_verts {
            edges.push(vec![0, i]);
        }
        // Constraint edges: p_i * p_j relationship
        for i in 1..n_verts {
            for j in (i + 1)..n_verts {
                edges.push(vec![i, j]);
            }
        }

        Self { vertices, edges }
    }

    /// Compute the first Betti number of this attack complex.
    ///
    /// beta_1 = dim(ker(delta_1)) - dim(im(delta_0))
    /// Since we have no 2-simplices, ker(delta_1) = all of C^1.
    /// So beta_1 = |edges| - rank(delta_0).
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        // No 2-simplices: delta_1 is a 0-by-|edges| zero matrix
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Full homological analysis of the factorization problem.
    pub fn analyze(&self) -> FactorizationAnalysis {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d0_rank = crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&d0, 1e-10);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        let b1 = betti_number(&d1, Some(&d0));

        let classification = match b1 {
            0 => FactorizationClass::Trivial,
            _ => FactorizationClass::SingleCycle,
        };

        FactorizationAnalysis {
            betti_1: b1,
            classification,
            delta_0_rank: d0_rank,
            n_vertices: self.vertices.len(),
            n_edges: self.edges.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_rsa_h1_equals_one() {
        let complex = RsaAttackComplex::standard();
        let b1 = complex.betti_1();
        // Triangle boundary: 3 edges, 3 vertices, 1 component, 0 faces
        // beta_1 = 3 - 3 + 1 = 1
        assert_eq!(
            b1, 1,
            "RSA attack complex must have h=1 (single factorization cycle)"
        );
    }

    #[test]
    fn test_standard_rsa_analysis() {
        let analysis = RsaAttackComplex::standard().analyze();
        assert_eq!(analysis.betti_1, 1);
        assert_eq!(analysis.classification, FactorizationClass::SingleCycle);
        assert_eq!(analysis.n_vertices, 3);
        assert_eq!(analysis.n_edges, 3);
        // delta_0 rank = |V| - components = 3 - 1 = 2
        assert_eq!(analysis.delta_0_rank, 2);
    }

    #[test]
    fn test_multi_prime_two_factors() {
        // N = p*q: same as standard RSA
        let complex = RsaAttackComplex::multi_prime(2);
        assert_eq!(complex.betti_1(), 1);
    }

    #[test]
    fn test_multi_prime_three_factors() {
        // N = p*q*r: 4 vertices, 6 edges
        // beta_1 = 6 - 4 + 1 = 3 = C(3,2)
        let complex = RsaAttackComplex::multi_prime(3);
        assert_eq!(
            complex.betti_1(),
            3,
            "Three-prime RSA has h=3: three independent factorization cycles"
        );
    }

    #[test]
    fn test_multi_prime_betti_formula() {
        // For k primes: beta_1 = C(k, 2) = k*(k-1)/2
        for k in 2..=5 {
            let complex = RsaAttackComplex::multi_prime(k);
            let expected = k * (k - 1) / 2;
            assert_eq!(
                complex.betti_1(),
                expected,
                "Multi-prime RSA with k={} factors should have h={}",
                k,
                expected
            );
        }
    }

    #[test]
    fn test_single_factor_trivial() {
        // N = p (single prime): 2 vertices, 1 edge (tree)
        let complex = RsaAttackComplex::multi_prime(1);
        assert_eq!(
            complex.betti_1(),
            0,
            "Single-factor is trivially factorable: h=0"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__factorization_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__factorization_complex.rs bytes=4243 sha256=a3aa42d3733f99e931008d9d91984d8cc794e3b83cfc8fff33b10a9959de4a96

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct RsaAttackComplex {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactorizationClass {
    Trivial,
    SingleCycle,
}

#[derive(Debug, Clone)]
pub struct FactorizationAnalysis {
    pub betti_1: usize,
    pub classification: FactorizationClass,
    pub delta_0_rank: usize,
    pub n_vertices: usize,
    pub n_edges: usize,
}

impl RsaAttackComplex {
    pub fn standard() -> Self {
        Self {
            vertices: vec![vec![0], vec![1], vec![2]],
            edges: vec![
                vec![0, 1], // N -> p: searching for first factor
                vec![0, 2], // N -> q: searching for second factor
                vec![1, 2], // p*q = N: the algebraic constraint
            ],
        }
    }

    pub fn multi_prime(num_factors: usize) -> Self {
        let n_verts = num_factors + 1; // N + each factor
        let vertices: Vec<Simplex> = (0..n_verts).map(|i| vec![i]).collect();

        let mut edges = Vec::new();
        for i in 1..n_verts {
            edges.push(vec![0, i]);
        }
        for i in 1..n_verts {
            for j in (i + 1)..n_verts {
                edges.push(vec![i, j]);
            }
        }

        Self { vertices, edges }
    }

    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    pub fn analyze(&self) -> FactorizationAnalysis {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d0_rank = crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&d0, 1e-10);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        let b1 = betti_number(&d1, Some(&d0));

        let classification = match b1 {
            0 => FactorizationClass::Trivial,
            _ => FactorizationClass::SingleCycle,
        };

        FactorizationAnalysis {
            betti_1: b1,
            classification,
            delta_0_rank: d0_rank,
            n_vertices: self.vertices.len(),
            n_edges: self.edges.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_rsa_h1_equals_one() {
        let complex = RsaAttackComplex::standard();
        let b1 = complex.betti_1();
        assert_eq!(
            b1, 1,
            "RSA attack complex must have h=1 (single factorization cycle)"
        );
    }

    #[test]
    fn test_standard_rsa_analysis() {
        let analysis = RsaAttackComplex::standard().analyze();
        assert_eq!(analysis.betti_1, 1);
        assert_eq!(analysis.classification, FactorizationClass::SingleCycle);
        assert_eq!(analysis.n_vertices, 3);
        assert_eq!(analysis.n_edges, 3);
        assert_eq!(analysis.delta_0_rank, 2);
    }

    #[test]
    fn test_multi_prime_two_factors() {
        let complex = RsaAttackComplex::multi_prime(2);
        assert_eq!(complex.betti_1(), 1);
    }

    #[test]
    fn test_multi_prime_three_factors() {
        let complex = RsaAttackComplex::multi_prime(3);
        assert_eq!(
            complex.betti_1(),
            3,
            "Three-prime RSA has h=3: three independent factorization cycles"
        );
    }

    #[test]
    fn test_multi_prime_betti_formula() {
        for k in 2..=5 {
            let complex = RsaAttackComplex::multi_prime(k);
            let expected = k * (k - 1) / 2;
            assert_eq!(
                complex.betti_1(),
                expected,
                "Multi-prime RSA with k={} factors should have h={}",
                k,
                expected
            );
        }
    }

    #[test]
    fn test_single_factor_trivial() {
        let complex = RsaAttackComplex::multi_prime(1);
        assert_eq!(
            complex.betti_1(),
            0,
            "Single-factor is trivially factorable: h=0"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__factorization_complex.rs
