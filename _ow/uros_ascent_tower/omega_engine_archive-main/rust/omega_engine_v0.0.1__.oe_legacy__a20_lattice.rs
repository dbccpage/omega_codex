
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
