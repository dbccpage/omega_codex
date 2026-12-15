// --- begin source: omega_engine_v0/fermionic_complex.rs bytes=8104 sha256=22fd3ac2d2bd57d2efe89ad8743070b145b67353977d253bf2c810c04c7ecc52
//! --- yaml
//! title: fermionic_complex
//! file_name: fermionic_complex.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fermionic_complex.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Z₂-graded Fermionic Chain Complex
//!
//! A chain complex where each chain group C_k is split into even/odd sectors
//! (Parity). The Euler characteristic encodes the partition function sign
//! structure; graded Betti numbers preserve homology by parity.

use crate::ascent::cohomological::ChainComplex;
use super::grassmann::Parity;

// ============================================================================
// GradedChainGroup
// ============================================================================

/// Z₂-graded rank: (even_rank, odd_rank) for a single degree k.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GradedChainGroup {
    pub even_rank: usize,
    pub odd_rank: usize,
}

impl GradedChainGroup {
    pub fn new(even_rank: usize, odd_rank: usize) -> Self {
        Self { even_rank, odd_rank }
    }

    pub fn total(&self) -> usize {
        self.even_rank + self.odd_rank
    }

    /// Sign-weighted contribution: (-1)^k is applied by the complex.
    pub fn signed_contribution(&self, k: i64) -> i64 {
        let sign = if k % 2 == 0 { 1 } else { -1 };
        sign * (self.even_rank as i64 - self.odd_rank as i64)
    }
}

// ============================================================================
// WeightedChainGroup
// ============================================================================

/// Z₂-graded chain group with physical weights: even_weight and odd_weight for degree k.
/// weighted_contribution(k) = (-1)^k * (even_weight - odd_weight); sum over k gives chi_weighted.
#[derive(Clone, Debug, PartialEq)]
pub struct WeightedChainGroup {
    pub even_weight: f64,
    pub odd_weight: f64,
}

impl WeightedChainGroup {
    pub fn new(even_weight: f64, odd_weight: f64) -> Self {
        Self { even_weight, odd_weight }
    }

    /// Contribution to weighted Euler characteristic: (-1)^k * (even_weight - odd_weight).
    pub fn weighted_contribution(&self, k: i64) -> f64 {
        let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
        sign * (self.even_weight - self.odd_weight)
    }
}

// ============================================================================
// FermionicChainComplex
// ============================================================================

/// Z₂-graded chain complex: underlying GF(2) complex plus parity per edge.
///
/// For a 1-complex (graph): C_0 = vertices (all even), C_1 = edges with
/// parity from the Z₂ cocycle. Euler characteristic = (e₀ - o₀) - (e₁ - o₁).
#[derive(Clone, Debug)]
pub struct FermionicChainComplex {
    /// Underlying chain complex (vertices → C_0, edges → C_1).
    pub chain: ChainComplex,
    /// Number of vertices (dim C_0).
    n_vertices: usize,
    /// Number of edges (dim C_1).
    n_edges: usize,
    /// Parity of each edge (index = edge index). Length = n_edges.
    edge_parity: Vec<Parity>,
    /// Optional H₁ kernel basis: each element is a cycle as list of edge indices.
    /// Used to compute graded Betti numbers for H₁.
    cycle_basis: Option<Vec<Vec<usize>>>,
}

impl FermionicChainComplex {
    /// Build from graph and edge parities.
    ///
    /// - `edges`: list of (u, v) with u < v, defining C_1.
    /// - `edge_parity`: one Parity per edge; length must equal `edges.len()`.
    /// - `cycle_basis`: optional H₁ kernel basis (each Vec = column indices for edges).
    pub fn from_graph(
        n_vertices: usize,
        edges: &[(usize, usize)],
        edge_parity: Vec<Parity>,
        cycle_basis: Option<Vec<Vec<usize>>>,
    ) -> Self {
        let n_edges = edges.len();
        assert_eq!(
            edge_parity.len(),
            n_edges,
            "edge_parity length must equal edges.len()"
        );
        let chain = ChainComplex::from_graph(n_vertices, edges);
        Self {
            chain,
            n_vertices,
            n_edges,
            edge_parity,
            cycle_basis,
        }
    }

    /// Euler characteristic of the graded complex: Σ (-1)^k (even_k - odd_k).
    /// Encodes the categorified partition function sign structure.
    pub fn euler_characteristic(&self) -> i64 {
        // C_0: vertices, all even (no vertex grading)
        let g0 = GradedChainGroup::new(self.n_vertices, 0);
        let even_1 = self.edge_parity.iter().filter(|&&p| p == Parity::Even).count();
        let odd_1 = self.edge_parity.iter().filter(|&&p| p == Parity::Odd).count();
        let g1 = GradedChainGroup::new(even_1, odd_1);
        g0.signed_contribution(0) + g1.signed_contribution(1)
    }

    /// Topological Euler characteristic: Σ (-1)^k dim(C_k) (ungraded).
    pub fn sign_euler(&self) -> i64 {
        (self.n_vertices as i64) - (self.n_edges as i64)
    }

    /// Graded Betti numbers for H_n: (even_rank, odd_rank).
    /// For n=0 we do not grade (return (b₀, 0)). For n=1 we use cycle_basis + edge_parity when available.
    pub fn graded_betti(&self, n: usize) -> (usize, usize) {
        if n == 0 {
            let b0 = self.chain.homology(0);
            return (b0, 0);
        }
        if n == 1 {
            let b1 = self.chain.homology(1);
            if let Some(ref basis) = self.cycle_basis {
                let mut even = 0usize;
                let mut odd = 0usize;
                for cycle in basis {
                    // Parity of cycle = XOR of parities of edges in the cycle
                    let mut p = Parity::Even;
                    for &ei in cycle {
                        if ei < self.edge_parity.len() {
                            p = p.compose(self.edge_parity[ei]);
                        }
                    }
                    if p == Parity::Even {
                        even += 1;
                    } else {
                        odd += 1;
                    }
                }
                return (even, odd);
            }
            return (b1, 0);
        }
        (0, 0)
    }

    /// Raw dimensions (n_vertices, n_edges) for callers that need them.
    pub fn dimensions(&self) -> (usize, usize) {
        (self.n_vertices, self.n_edges)
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coend_sign::compute_h1_kernel_basis;

    #[test]
    fn chain_bipartite_sign_free_chi() {
        // 4-site chain: 4 vertices, 3 edges. All edges even (positive hopping) -> chi = 4 - 0 = 4 (or 4 - (3-0) = 1 for sign-weighted).
        let n = 4;
        let edges = vec![(0, 1), (1, 2), (2, 3)];
        let edge_parity = vec![Parity::Even, Parity::Even, Parity::Even];
        let (_, kernel) = compute_h1_kernel_basis(n, &edges);
        let complex = FermionicChainComplex::from_graph(n, &edges, edge_parity, Some(kernel));
        assert_eq!(complex.euler_characteristic(), 4 - 3); // (e0-o0) - (e1-o1) = 4 - 3
        assert_eq!(complex.chain.homology(1), 0, "chain has no H1 cycles");
    }

    #[test]
    fn triangle_frustrated_non_trivial_chi() {
        // Triangle: 3 vertices, 3 edges. One odd edge -> (e1, o1) = (2, 1), chi = 3 - (2-1) = 2.
        let n = 3;
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let edge_parity = vec![Parity::Even, Parity::Even, Parity::Odd];
        let (h1, kernel) = compute_h1_kernel_basis(n, &edges);
        assert_eq!(h1, 1, "triangle has one H1 cycle");
        let complex = FermionicChainComplex::from_graph(n, &edges, edge_parity, Some(kernel));
        assert_eq!(complex.graded_betti(1), (0, 1), "single cycle is odd/frustrated");
    }
}
// --- end source: omega_engine_v0/fermionic_complex.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fermionic_complex.rs bytes=794 sha256=39decec36fa686c833f7b7c7a96cc87987098fa0f95d2839b67aa7a34fd5e578
//! Fermionic chain complex — stub pending re-implementation.

use serde::{Deserialize, Serialize};

/// Fermionic chain complex for sign topology analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicChainComplex {
    pub dimension: usize,
    pub is_orientable: bool,
}

impl FermionicChainComplex {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            is_orientable: true,
        }
    }

    /// Graded Betti numbers at given dimension.
    /// Returns (positive_cycles, frustrated_cycles).
    pub fn graded_betti(&self, _dim: usize) -> (usize, usize) {
        (0, 0)
    }

    /// Euler characteristic — stub returns 0.
    pub fn euler_characteristic(&self) -> i64 {
        0
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fermionic_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fermionic_complex.rs bytes=517 sha256=28dff05a4e17373bccbb41b0f936917ba9d7d51482872a5af19a2f98b29760da

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicChainComplex {
    pub dimension: usize,
    pub is_orientable: bool,
}

impl FermionicChainComplex {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            is_orientable: true,
        }
    }

    pub fn graded_betti(&self, _dim: usize) -> (usize, usize) {
        (0, 0)
    }

    pub fn euler_characteristic(&self) -> i64 {
        0
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fermionic_complex.rs
