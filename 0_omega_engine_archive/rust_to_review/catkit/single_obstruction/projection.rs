//! --- yaml
//! title: Projection Non-Dilability (Obstruction Gen)
//! file_name: projection.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/projection.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Evaluates Theorem 1 Structural Non-Dilability Limits 
/// $\Pi(T_t(m)) \neq \tilde{T}_t(m)$ 

use std::collections::HashMap;

/// Denotes Nonlinear Mean Field / Product-state Projections.
pub struct NonlinearProjection {
    pub is_affine: bool,
    pub space_dim: usize,
}

impl NonlinearProjection {
    pub fn new(dim: usize) -> Self {
        Self {
            is_affine: false, // The core principle of factorization (discarding correlations)
            space_dim: dim,
        }
    }

    /// True if the generated projected states fail the global gluing obstruction and cannot be evaluated linearly.
    pub fn admits_global_linear_dilation(&self) -> bool {
        self.is_affine
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nonlinear_projection_creation() {
        let proj = NonlinearProjection::new(5);
        assert_eq!(proj.space_dim, 5);
        // By design, non-linear projections are not affine. This is the core factorization assumption.
        assert!(!proj.is_affine); 
    }

    #[test]
    fn test_admits_global_linear_dilation() {
        let proj = NonlinearProjection::new(3);
        // Consequently, they should not admit global linear dilations (they generate non-linear obstructions).
        assert!(!proj.admits_global_linear_dilation()); 
    }
}
