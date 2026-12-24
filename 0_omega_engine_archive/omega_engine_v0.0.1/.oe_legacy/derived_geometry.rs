
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DerivedStackGeometry {
    pub stack_dimension: usize,
    pub coherent_sheaves: usize,
}

impl DerivedStackGeometry {
    pub fn new(stack_dimension: usize) -> Self {
        Self {
            stack_dimension,
            coherent_sheaves: 1,
        }
    }

    pub fn from_betti(beta_0: usize, beta_1: usize) -> Self {
        Self {
            stack_dimension: beta_1,
            coherent_sheaves: beta_0.max(1),
        }
    }

    pub fn from_sheaf(local_sections: usize, l1_obstruction: f64, surviving: usize) -> Self {
        let dim = if l1_obstruction > 1e-6 {
            l1_obstruction.ceil() as usize
        } else {
            0
        };
        Self {
            stack_dimension: dim,
            coherent_sheaves: surviving.max(1).min(local_sections),
        }
    }

    pub fn expand_derived_stack(&mut self) -> usize {
        self.coherent_sheaves += 1;
        self.coherent_sheaves
    }

    pub fn is_derived(&self) -> bool {
        self.stack_dimension > 0
    }

    pub fn everett_branch_count(&self) -> usize {
        self.coherent_sheaves
    }

    pub fn defect_density(&self) -> f64 {
        if self.coherent_sheaves == 0 {
            f64::INFINITY
        } else {
            self.stack_dimension as f64 / self.coherent_sheaves as f64
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_flat_space() {
        let g = DerivedStackGeometry::from_betti(1, 0);
        assert!(!g.is_derived());
        assert_eq!(g.stack_dimension, 0);
        assert_eq!(g.coherent_sheaves, 1);
    }

    #[test]
    fn test_derived_from_betti() {
        let g = DerivedStackGeometry::from_betti(2, 3);
        assert!(g.is_derived());
        assert_eq!(g.stack_dimension, 3);
        assert_eq!(g.coherent_sheaves, 2);
        assert_eq!(g.everett_branch_count(), 2);
    }

    #[test]
    fn test_expand_derived_stack() {
        let mut g = DerivedStackGeometry::new(1);
        assert_eq!(g.coherent_sheaves, 1);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 2);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_from_sheaf_with_obstruction() {
        let g = DerivedStackGeometry::from_sheaf(5, 2.3, 3);
        assert_eq!(g.stack_dimension, 3); // ceil(2.3) = 3
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_defect_density() {
        let g = DerivedStackGeometry::from_betti(2, 4);
        assert!((g.defect_density() - 2.0).abs() < 1e-10);
    }
}
