// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l167__a20_lattice.rs bytes=4652 sha256=80c7a6c6afd47f8dd3fce398172c1884c0e6a8b04afc37630ace0f2c13650c9e
//! --- yaml
//! title: a20_lattice
//! file_name: a20_lattice.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l167/a20_lattice.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: A20 Root Lattice (Weyl Symmetry Group)
//! substrate: Rust
//! content_hash: 7fa37212d413b5fb603a8fd97b5f546b899d73aed53dbf9de0d1947f914dfc56
//! version: 2
//! ---
//! # O9: A20 Root Lattice
//! Represents the 20-dimensional discrete Weyl group reflections over the 21
//! foundational operational primitives of the reasoning engine. Acts as a symmetry generator.
//! A Koroviev critique mathematically behaves as a Weyl reflection across a root hyperplane
//! ($e_i - e_j$) flipping the trajectory of the reasoning space.

use serde::{Deserialize, Serialize};

/// Represents the geometric boundary state coordinates inside the reasoning space.
/// Must have exactly 21 primitives, and coordinate differences must sum to 0
/// (the defining constraint of the A_n root lattice).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ReasoningState {
    pub coordinates: Vec<f64>,
}

impl Default for ReasoningState {
    fn default() -> Self {
        Self::new()
    }
}

impl ReasoningState {
    pub fn new() -> Self {
        Self {
            coordinates: vec![0.0; 21],
        }
    }

    /// Verifies the point resides precisely on the constraint hyperplane defined by the A20 symmetry.
    pub fn is_valid(&self) -> bool {
        self.coordinates.iter().sum::<f64>().abs() < 1e-9 && self.coordinates.len() == 21
    }
}

/// Represents the pairwise differences between elements e_i - e_j defining the A_n hyperplane.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RootVector {
    pub i: usize,
    pub j: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LieRootLatticeA20 {
    pub dimension: usize,
    pub active_primitives: usize,
    pub operations: usize,
    /// 21 choose 2 = 210 explicit critique axes in the reasoning space.
    pub roots: Vec<RootVector>,
}

impl Default for LieRootLatticeA20 {
    fn default() -> Self {
        Self::new()
    }
}

impl LieRootLatticeA20 {
    pub fn new() -> Self {
        // Formally A_{n} requires n+1 primitives in an n-dimensional hyperplane.
        let mut roots = Vec::with_capacity(210);
        for i in 0..21 {
            for j in (i + 1)..21 {
                roots.push(RootVector { i, j });
            }
        }

        Self {
            dimension: 20,
            active_primitives: 21,
            operations: 0,
            roots,
        }
    }

    /// Evaluates a logic reflection (e.g. Koroviev critique) mapping the transition symmetry.
    /// This resolves the constraint tension by swapping the imbalance between the two primitive coordinates.
    pub fn execute_weyl_reflection(&mut self, state: &mut ReasoningState, root: &RootVector) {
        // e_i - e_j : A Weyl reflection across the root constraint hyperplane.
        let delta = state.coordinates[root.i] - state.coordinates[root.j];
        state.coordinates[root.i] -= delta;
        state.coordinates[root.j] += delta;

        self.operations += 1;
    }
}

pub trait SymmetryGenerator {
    fn reflect_across_hyperplane(&mut self, state: &mut ReasoningState, i: usize, j: usize);
}

impl SymmetryGenerator for LieRootLatticeA20 {
    fn reflect_across_hyperplane(&mut self, state: &mut ReasoningState, i: usize, j: usize) {
        let root = RootVector { i, j };
        self.execute_weyl_reflection(state, &root);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weyl_reflection_preserves_hyperplane() {
        let mut lattice = LieRootLatticeA20::new();
        let mut state = ReasoningState::new();

        // Introduce a tension between generation and critique
        state.coordinates[4] = 1.0; // Arbitrary index for Jester Critique
        state.coordinates[8] = -1.0; // Arbitrary index
        assert!(state.is_valid());

        // Reflecting state across that boundary
        let root = RootVector { i: 4, j: 8 };
        lattice.execute_weyl_reflection(&mut state, &root);

        // Imbalance is swapped.
        assert_eq!(state.coordinates[4], -1.0);
        assert_eq!(state.coordinates[8], 1.0);

        // Vector remains squarely on the hyperplane root constraint.
        assert!(state.is_valid());
        assert_eq!(lattice.operations, 1);
        assert_eq!(lattice.roots.len(), 210);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l167__a20_lattice.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__a20_lattice.rs bytes=2801 sha256=7b89e514bb2d8c70a43ac457d172a3116d6807d66e19fdcf1b2d5ac3432637a8

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ReasoningState {
    pub coordinates: Vec<f64>,
}

impl Default for ReasoningState {
    fn default() -> Self {
        Self::new()
    }
}

impl ReasoningState {
    pub fn new() -> Self {
        Self {
            coordinates: vec![0.0; 21],
        }
    }

    pub fn is_valid(&self) -> bool {
        self.coordinates.iter().sum::<f64>().abs() < 1e-9 && self.coordinates.len() == 21
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RootVector {
    pub i: usize,
    pub j: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LieRootLatticeA20 {
    pub dimension: usize,
    pub active_primitives: usize,
    pub operations: usize,
    pub roots: Vec<RootVector>,
}

impl Default for LieRootLatticeA20 {
    fn default() -> Self {
        Self::new()
    }
}

impl LieRootLatticeA20 {
    pub fn new() -> Self {
        let mut roots = Vec::with_capacity(210);
        for i in 0..21 {
            for j in (i + 1)..21 {
                roots.push(RootVector { i, j });
            }
        }

        Self {
            dimension: 20,
            active_primitives: 21,
            operations: 0,
            roots,
        }
    }

    pub fn execute_weyl_reflection(&mut self, state: &mut ReasoningState, root: &RootVector) {
        let delta = state.coordinates[root.i] - state.coordinates[root.j];
        state.coordinates[root.i] -= delta;
        state.coordinates[root.j] += delta;

        self.operations += 1;
    }
}

pub trait SymmetryGenerator {
    fn reflect_across_hyperplane(&mut self, state: &mut ReasoningState, i: usize, j: usize);
}

impl SymmetryGenerator for LieRootLatticeA20 {
    fn reflect_across_hyperplane(&mut self, state: &mut ReasoningState, i: usize, j: usize) {
        let root = RootVector { i, j };
        self.execute_weyl_reflection(state, &root);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weyl_reflection_preserves_hyperplane() {
        let mut lattice = LieRootLatticeA20::new();
        let mut state = ReasoningState::new();

        state.coordinates[4] = 1.0; // Arbitrary index for Jester Critique
        state.coordinates[8] = -1.0; // Arbitrary index
        assert!(state.is_valid());

        let root = RootVector { i: 4, j: 8 };
        lattice.execute_weyl_reflection(&mut state, &root);

        assert_eq!(state.coordinates[4], -1.0);
        assert_eq!(state.coordinates[8], 1.0);

        assert!(state.is_valid());
        assert_eq!(lattice.operations, 1);
        assert_eq!(lattice.roots.len(), 210);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__a20_lattice.rs
