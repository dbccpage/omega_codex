// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l420__a20_root_lattice.rs bytes=8870 sha256=fafa9cf45a0103754b448ecf41d7b5288412d8ea84d133f84157bfc25b050deb
//! --- yaml
//! title: a20_root_lattice
//! file_name: a20_root_lattice.rs
//! file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l420/a20_root_lattice.rs
//! status: Coal
//! invariance_level: Tier 18
//! logic_system: Coxeter Geometry
//! substrate: Rust
//! version: 1
//! content_hash: e4a59c13e7d82b31db76496c20becb5039401d0b129a0c31cc231af1510c2a25
//! version: 1
//! ---
//!
//! # λ-420: The A20 Root System
//!
//! The Omega Engine is built of 420 formal Lambdas. This is not an arbitrary count.
//!
//! The engine's constraint manifold is defined by 21 fundamental interacting generators
//! (structural laws) that operate under a strict global conservation constraint:
//!
//! x_1 + x_2 + ... + x_{21} = 0
//!
//! This constraint manifold forms the A_20 Root Lattice.
//!
//! The valid edge movements (local inferences, MC updates, discrete differentials)
//! that strictly preserve this global constraint are the root vectors:
//! e_i - e_j (for i != j)
//!
//! For A_20, there are exactly 20 * 21 = 420 unique roots (210 positive, 210 negative).
//! The 420 formal Lambdas of the engine ARE these 420 topological directions.
//!
//! This module formalizes the A_20 coordinate system, allowing the engine's
//! Sheaf Laplacian and Autopoietic Iterator to conduct highly symmetrical,
//! energy-minimal traversals (gradient descents) across the constraint manifold.

use serde::{Deserialize, Serialize};

/// The dimension of the A_20 lattice embedding space (R^21).
pub const A20_DIMENSION: usize = 21;
/// The exact number of structural lambdas in the Omega Engine.
pub const TOTAL_ROOT_LAMBDAS: usize = 420;

/// A formal root vector in the A20 lattice. Represents a valid, constraint-preserving
/// computational transformation (a single step of reasoning or state update).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RootVector {
    /// The index (1-based for naming, though internally 0-based is used) of the positive component (e_i)
    pub i: usize,
    /// The index of the negative component (-e_j)
    pub j: usize,
}

impl RootVector {
    /// Applies this root vector as a discrete difference operator (e_i - e_j) to a given state.
    /// This is the microscopic edge operation that builds the Graph Laplacian.
    pub fn apply_differential(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        state[self.i] - state[self.j]
    }
}

/// The complete structural constraint network representing the reasoning manifold.
pub struct A20RootLattice {
    /// The 420 directional transformations.
    pub roots: Vec<RootVector>,
    /// The fundamental cycles $|E| - |V| + 1$ tracked for $H^1$ topological parity.
    pub fundamental_cycles: Vec<Vec<usize>>,
}

impl A20RootLattice {
    /// Constructs the complete A20 root system representing the 420 valid inference directions.
    pub fn build() -> Self {
        let mut roots = Vec::with_capacity(TOTAL_ROOT_LAMBDAS);

        for i in 0..A20_DIMENSION {
            for j in 0..A20_DIMENSION {
                if i != j {
                    roots.push(RootVector { i, j });
                }
            }
        }

        assert_eq!(
            roots.len(),
            TOTAL_ROOT_LAMBDAS,
            "A_20 must contain exactly 420 roots."
        );

        // Build the spanning tree to extract the |E| - |V| + 1 fundamental cycles
        let mut fundamental_cycles = Vec::new();
        let mut parent = vec![None; A20_DIMENSION];
        let mut depth = vec![0; A20_DIMENSION];

        // A simple BFS to construct a spanning tree. We construct an undirected adjacency list from the positive roots.
        let mut adj = vec![vec![]; A20_DIMENSION];
        for (edge_index, root) in roots.iter().enumerate() {
            if root.i < root.j {
                adj[root.i].push((root.j, edge_index));
                adj[root.j].push((root.i, edge_index));
            }
        }

        let mut queue = std::collections::VecDeque::new();
        let mut visited = vec![false; A20_DIMENSION];

        visited[0] = true;
        queue.push_back(0);

        while let Some(u) = queue.pop_front() {
            for &(v, edge_idx) in &adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = Some((u, edge_idx));
                    depth[v] = depth[u] + 1;
                    queue.push_back(v);
                } else if parent[u].map_or(true, |(p, _)| p != v) && depth[u] >= depth[v] {
                    // Back-edge found: implies a fundamental cycle!
                    let mut cycle = vec![edge_idx];
                    let mut curr_u = u;
                    let mut curr_v = v;

                    while depth[curr_u] > depth[curr_v] {
                        let (p, e) = parent[curr_u].unwrap();
                        cycle.push(e);
                        curr_u = p;
                    }
                    while depth[curr_v] > depth[curr_u] {
                        let (p, e) = parent[curr_v].unwrap();
                        cycle.push(e);
                        curr_v = p;
                    }
                    while curr_u != curr_v {
                        let (p1, e1) = parent[curr_u].unwrap();
                        cycle.push(e1);
                        curr_u = p1;

                        let (p2, e2) = parent[curr_v].unwrap();
                        cycle.push(e2);
                        curr_v = p2;
                    }
                    fundamental_cycles.push(cycle);
                }
            }
        }

        Self {
            roots,
            fundamental_cycles,
        }
    }

    /// Evaluates the local Laplacian Dirichlet Energy of a specific state configuration.
    /// E = 1/2 \sum (x_i - x_j)^2 across all valid root directions.
    /// Minimizing this energy resolves topological frustration via heat flow.
    pub fn compute_dirichlet_energy(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        let mut total_energy = 0.0;
        for root in &self.roots {
            let diff = root.apply_differential(state);
            total_energy += diff * diff;
        }
        // Multiply by 1/2 to avoid double counting the identical contribution of positive and negative roots.
        total_energy * 0.5
    }

    /// Computes the precise L1 boundary defect measure (number of crossed thresholds)
    /// This equates to evaluating how many lattice facets are violated by a boolean/sign assignment.
    pub fn compute_l1_defect_density(&self, sign_state: &[i8; A20_DIMENSION]) -> usize {
        let mut boundary_crossings = 0;
        // Optimization: only check positive roots to avoid double counting the boundary size
        for root in &self.roots {
            if root.i < root.j {
                if sign_state[root.i] != sign_state[root.j] {
                    boundary_crossings += 1;
                }
            }
        }
        boundary_crossings
    }

    /// Evaluates the true $H^1(\mathbb{Z}_2)$ obstruction by computing cycle parities.
    /// Uses an intrinsic edge-sign field rather than a vertex-sign field constraint.
    pub fn compute_h1_cohomology(&self, edge_sign_field: &[i8]) -> usize {
        let mut frustrated_cycles = 0;
        for cycle in &self.fundamental_cycles {
            let mut parity = 1;
            for &edge_idx in cycle {
                parity *= edge_sign_field[edge_idx];
            }
            if parity == -1 {
                frustrated_cycles += 1;
            }
        }
        frustrated_cycles
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_a20_generation() {
        let lattice = A20RootLattice::build();
        assert_eq!(lattice.roots.len(), 420);

        // Count positive and negative roots
        let mut pos_count = 0;
        let mut neg_count = 0;
        for r in &lattice.roots {
            if r.i < r.j {
                pos_count += 1;
            } else {
                neg_count += 1;
            }
        }

        assert_eq!(pos_count, 210);
        assert_eq!(neg_count, 210);
    }

    #[test]
    fn test_l1_defect_geometry() {
        let lattice = A20RootLattice::build();

        // Define a boolean partition (cut) on the 21-dimensional space
        let mut state = [1i8; A20_DIMENSION];
        // Flip exactly one dimension to -1.
        // In A_20, this creates a boundary with the other 20 dimensions.
        state[0] = -1;

        let defect = lattice.compute_l1_defect_density(&state);

        // The L1 defect (number of boundaries crossed) should be exactly 20.
        assert_eq!(defect, 20);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l420__a20_root_lattice.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__a20_root_lattice.rs bytes=5087 sha256=25f44291b3996a65a1f6efe0e0f792e809e61efc093f3248cec311d028137a20

use serde::{Deserialize, Serialize};

pub const A20_DIMENSION: usize = 21;
pub const TOTAL_ROOT_LAMBDAS: usize = 420;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RootVector {
    pub i: usize,
    pub j: usize,
}

impl RootVector {
    pub fn apply_differential(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        state[self.i] - state[self.j]
    }
}

pub struct A20RootLattice {
    pub roots: Vec<RootVector>,
    pub fundamental_cycles: Vec<Vec<usize>>,
}

impl A20RootLattice {
    pub fn build() -> Self {
        let mut roots = Vec::with_capacity(TOTAL_ROOT_LAMBDAS);

        for i in 0..A20_DIMENSION {
            for j in 0..A20_DIMENSION {
                if i != j {
                    roots.push(RootVector { i, j });
                }
            }
        }

        assert_eq!(
            roots.len(),
            TOTAL_ROOT_LAMBDAS,
            "A_20 must contain exactly 420 roots."
        );

        let mut fundamental_cycles = Vec::new();
        let mut parent = vec![None; A20_DIMENSION];
        let mut depth = vec![0; A20_DIMENSION];

        let mut adj = vec![vec![]; A20_DIMENSION];
        for (edge_index, root) in roots.iter().enumerate() {
            if root.i < root.j {
                adj[root.i].push((root.j, edge_index));
                adj[root.j].push((root.i, edge_index));
            }
        }

        let mut queue = std::collections::VecDeque::new();
        let mut visited = vec![false; A20_DIMENSION];

        visited[0] = true;
        queue.push_back(0);

        while let Some(u) = queue.pop_front() {
            for &(v, edge_idx) in &adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = Some((u, edge_idx));
                    depth[v] = depth[u] + 1;
                    queue.push_back(v);
                } else if parent[u].map_or(true, |(p, _)| p != v) && depth[u] >= depth[v] {
                    let mut cycle = vec![edge_idx];
                    let mut curr_u = u;
                    let mut curr_v = v;

                    while depth[curr_u] > depth[curr_v] {
                        let (p, e) = parent[curr_u].unwrap();
                        cycle.push(e);
                        curr_u = p;
                    }
                    while depth[curr_v] > depth[curr_u] {
                        let (p, e) = parent[curr_v].unwrap();
                        cycle.push(e);
                        curr_v = p;
                    }
                    while curr_u != curr_v {
                        let (p1, e1) = parent[curr_u].unwrap();
                        cycle.push(e1);
                        curr_u = p1;

                        let (p2, e2) = parent[curr_v].unwrap();
                        cycle.push(e2);
                        curr_v = p2;
                    }
                    fundamental_cycles.push(cycle);
                }
            }
        }

        Self {
            roots,
            fundamental_cycles,
        }
    }

    pub fn compute_dirichlet_energy(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        let mut total_energy = 0.0;
        for root in &self.roots {
            let diff = root.apply_differential(state);
            total_energy += diff * diff;
        }
        total_energy * 0.5
    }

    pub fn compute_l1_defect_density(&self, sign_state: &[i8; A20_DIMENSION]) -> usize {
        let mut boundary_crossings = 0;
        for root in &self.roots {
            if root.i < root.j {
                if sign_state[root.i] != sign_state[root.j] {
                    boundary_crossings += 1;
                }
            }
        }
        boundary_crossings
    }

    pub fn compute_h1_cohomology(&self, edge_sign_field: &[i8]) -> usize {
        let mut frustrated_cycles = 0;
        for cycle in &self.fundamental_cycles {
            let mut parity = 1;
            for &edge_idx in cycle {
                parity *= edge_sign_field[edge_idx];
            }
            if parity == -1 {
                frustrated_cycles += 1;
            }
        }
        frustrated_cycles
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_a20_generation() {
        let lattice = A20RootLattice::build();
        assert_eq!(lattice.roots.len(), 420);

        let mut pos_count = 0;
        let mut neg_count = 0;
        for r in &lattice.roots {
            if r.i < r.j {
                pos_count += 1;
            } else {
                neg_count += 1;
            }
        }

        assert_eq!(pos_count, 210);
        assert_eq!(neg_count, 210);
    }

    #[test]
    fn test_l1_defect_geometry() {
        let lattice = A20RootLattice::build();

        let mut state = [1i8; A20_DIMENSION];
        state[0] = -1;

        let defect = lattice.compute_l1_defect_density(&state);

        assert_eq!(defect, 20);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__a20_root_lattice.rs
