//! --- yaml
//! title: sign_problem
//! file_name: sign_problem.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/sign_problem.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Sign Problem Engine (ANA000000003: Fermion Sign Problem)
//
// Implements the Betti Number Hypothesis:
// The sign problem is a topological obstruction in the effective worldline graph.
// beta_c corresponds to a percolation transition where H^1(G) jumps.

use rand::prelude::*;

/// A lattice complex representing the effective worldline graph.
pub struct LatticeComplex {
    pub num_vertices: usize,
    pub edges: Vec<(usize, usize)>, // Canonical edges (min < max)
    pub L: usize,
    pub T: usize,
}

impl LatticeComplex {
    /// Build a new lattice complex with the given parameters.
    pub fn new(L: usize, T: usize, p_hop: f64) -> Self {
        let num_vertices = L * T;
        // Pre-allocate edge capacity: vertical edges + some hoppings
        let mut edges = Vec::with_capacity(num_vertices + (num_vertices as f64 * p_hop) as usize);

        let mut rng = rand::rng();

        for t in 0..T {
            let next_t = (t + 1) % T;
            for x in 0..L {
                let u = t * L + x;
                
                // Vertical edge (always present)
                let v_up = next_t * L + x;
                Self::add_edge(&mut edges, u, v_up);

                // Hopping edge (probabilistic)
                if rng.random::<f64>() < p_hop {
                    let next_x = (x + 1) % L;
                    let v_hop = next_t * L + next_x;
                    Self::add_edge(&mut edges, u, v_hop);
                }
            }
        }

        LatticeComplex {
            num_vertices,
            edges,
            L,
            T,
        }
    }

    #[inline(always)]
    fn add_edge(edges: &mut Vec<(usize, usize)>, u: usize, v: usize) {
        if u < v {
            edges.push((u, v));
        } else {
            edges.push((v, u));
        }
    }

    /// Compute the first Betti number beta_1.
    /// beta_1 = |E| - |V| + |Connected Components|
    ///
    /// Optimized using Disjoint Set Union (DSU) with Path Compression and Union-by-Rank.
    /// Complexity: O(E * alpha(V)) where alpha is the inverse Ackermann function.
    pub fn compute_betti_one(&self) -> usize {
        let v_count = self.num_vertices;
        let e_count = self.edges.len();
        
        if v_count == 0 {
            return 0;
        }

        let mut parent: Vec<usize> = (0..v_count).collect();
        let mut rank: Vec<u8> = vec![0; v_count];
        let mut components = v_count;

        for &(u, v) in &self.edges {
            let root_u = Self::find(&mut parent, u);
            let root_v = Self::find(&mut parent, v);

            if root_u != root_v {
                // Union by rank
                if rank[root_u] < rank[root_v] {
                    parent[root_u] = root_v;
                } else if rank[root_u] > rank[root_v] {
                    parent[root_v] = root_u;
                } else {
                    parent[root_v] = root_u;
                    rank[root_u] += 1;
                }
                components -= 1;
            }
        }

        if e_count + components > v_count {
            e_count + components - v_count
        } else {
            0
        }
    }

    #[inline(always)]
    fn find(parent: &mut Vec<usize>, i: usize) -> usize {
        if parent[i] != i {
            parent[i] = Self::find(parent, parent[i]); // Path compression
        }
        parent[i]
    }
}

// PyO3 Wrapper
use pyo3::prelude::*;

#[pyfunction]
pub fn compute_sign_problem_betti(l: usize, t: usize, p_hop: f64) -> PyResult<usize> {
    let complex = LatticeComplex::new(l, t, p_hop);
    Ok(complex.compute_betti_one())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_lattice_zero_l() {
        let complex = LatticeComplex::new(0, 10, 0.5);
        assert_eq!(complex.num_vertices, 0);
        assert_eq!(complex.compute_betti_one(), 0);
    }

    #[test]
    fn test_empty_lattice_zero_t() {
        let complex = LatticeComplex::new(10, 0, 0.5);
        assert_eq!(complex.num_vertices, 0);
        assert_eq!(complex.compute_betti_one(), 0);
    }

    #[test]
    fn test_chain_l1_no_hops() {
        // L=1, T=4, p_hop=0.0
        // Vertices: 0,1,2,3. Edges: (0,1),(1,2),(2,3),(0,3) [periodic]
        // Single cycle → V=4, E=4, CC=1 → β₁ = 4 - 4 + 1 = 1
        let complex = LatticeComplex::new(1, 4, 0.0);
        assert_eq!(complex.num_vertices, 4);
        assert_eq!(complex.edges.len(), 4);
        assert_eq!(complex.compute_betti_one(), 1);
    }

    #[test]
    fn test_chain_l2_no_hops() {
        // L=2, T=2, p_hop=0.0
        // Two independent cycles through periodic boundary
        // V=4, E=4, CC=2 → β₁ = 4 - 4 + 2 = 2
        let complex = LatticeComplex::new(2, 2, 0.0);
        assert_eq!(complex.num_vertices, 4);
        assert_eq!(complex.edges.len(), 4);
        assert_eq!(complex.compute_betti_one(), 2);
    }

    #[test]
    fn test_tree_has_zero_betti() {
        // Star graph: 0-1, 0-2, 0-3 (tree)
        // V=4, E=3, CC=1 → β₁ = 3 - 4 + 1 = 0
        let complex = LatticeComplex {
            num_vertices: 4,
            edges: vec![(0, 1), (0, 2), (0, 3)],
            L: 2,
            T: 2,
        };
        assert_eq!(complex.compute_betti_one(), 0);
    }

    #[test]
    fn test_single_cycle_has_betti_one() {
        // Cycle: 0-1-2-3-0
        // V=4, E=4, CC=1 → β₁ = 4 - 4 + 1 = 1
        let complex = LatticeComplex {
            num_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3), (0, 3)],
            L: 2,
            T: 2,
        };
        assert_eq!(complex.compute_betti_one(), 1);
    }

    #[test]
    fn test_two_disjoint_cycles() {
        // Two disjoint triangles: {0,1,2} and {3,4,5}
        // V=6, E=6, CC=2 → β₁ = 6 - 6 + 2 = 2
        let complex = LatticeComplex {
            num_vertices: 6,
            edges: vec![(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)],
            L: 2,
            T: 3,
        };
        assert_eq!(complex.compute_betti_one(), 2);
    }

    #[test]
    fn test_disconnected_pairs_zero_betti() {
        // 3 disconnected edges (trees)
        // V=6, E=3, CC=3 → β₁ = 3 - 6 + 3 = 0
        let complex = LatticeComplex {
            num_vertices: 6,
            edges: vec![(0, 1), (2, 3), (4, 5)],
            L: 2,
            T: 3,
        };
        assert_eq!(complex.compute_betti_one(), 0);
    }

    #[test]
    fn test_complete_graph_k4() {
        // K₄: 4 vertices, 6 edges, 1 component
        // β₁ = 6 - 4 + 1 = 3
        let complex = LatticeComplex {
            num_vertices: 4,
            edges: vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
            L: 2,
            T: 2,
        };
        assert_eq!(complex.compute_betti_one(), 3);
    }

    #[test]
    fn test_cycle_with_tail() {
        // Cycle (1-2-3-4-1) with tail (0-1)
        // V=5, E=5, CC=1 → β₁ = 5 - 5 + 1 = 1
        let complex = LatticeComplex {
            num_vertices: 5,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (1, 4)],
            L: 2,
            T: 3,
        };
        assert_eq!(complex.compute_betti_one(), 1);
    }

    #[test]
    fn test_edge_normalization() {
        // All edges from LatticeComplex::new should satisfy u < v
        let complex = LatticeComplex::new(3, 3, 0.0);
        for &(u, v) in &complex.edges {
            assert!(u < v, "Edge ({}, {}) not normalized", u, v);
        }
    }

    #[test]
    fn test_isolated_vertices_zero_betti() {
        // No edges at all
        let complex = LatticeComplex {
            num_vertices: 5,
            edges: vec![],
            L: 1,
            T: 5,
        };
        assert_eq!(complex.compute_betti_one(), 0);
    }

    #[test]
    fn test_large_lattice_no_panic() {
        // Smoke test: large lattice computes without panic
        let complex = LatticeComplex::new(10, 10, 0.5);
        assert_eq!(complex.num_vertices, 100);
        let _betti = complex.compute_betti_one();
    }
}
