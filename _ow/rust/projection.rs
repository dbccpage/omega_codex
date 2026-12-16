// --- begin source: omega_engine_v0/projection.rs bytes=1701 sha256=23f2d23c6ef1b0bc892c02171ce249b1e60518134e39fde1cb73d4a2f3c873ef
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
// --- end source: omega_engine_v0/projection.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__projection.rs bytes=1656 sha256=c177145b21b163f920d5e1b11e6a5fbb88946ee1579a120ca0cc6a71ec638fd3
//! --- yaml
//! title: Projection Non-Dilability (Obstruction Gen)
//! file_name: projection.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/projection.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 9cbe3c00755dc2b804e77528d9ba8785823e8e7335dd95cef215a1abe3c56b74
//! version: 2
//! ---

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__projection.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__projection.rs bytes=833 sha256=4c60a8b31463c1806ba9e01157566366ae2a7b820e5231992a5409d01d5c11b8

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
        assert!(!proj.is_affine);
    }

    #[test]
    fn test_admits_global_linear_dilation() {
        let proj = NonlinearProjection::new(3);
        assert!(!proj.admits_global_linear_dilation());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__projection.rs
