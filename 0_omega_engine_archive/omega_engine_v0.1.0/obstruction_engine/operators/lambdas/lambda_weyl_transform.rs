use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::zero_sum_types::{ZeroSumCoordinateState21, PositiveRootIndex};

/// A pure transform object enforcing a Single Weyl Reflection action.
#[derive(Debug, Clone)]
pub struct WeylReflectionTransform {
    pub root: PositiveRootIndex,
}

impl WeylReflectionTransform {
    pub fn new(root: PositiveRootIndex) -> Self {
        Self { root }
    }

    /// Applies the coordinate transformation functionally, returning a fresh state.
    /// Does NOT mutate the input state or the transform object.
    pub fn apply(&self, state: &ZeroSumCoordinateState21) -> ZeroSumCoordinateState21 {
        let mut next_state = state.clone();
        
        let i = self.root.i;
        let j = self.root.j;
        
        // Ensure bounds to avoid panic
        if i < 21 && j < 21 {
            next_state.coordinates.swap(i, j);
        }
        
        next_state
    }
}

