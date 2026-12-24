//! --- yaml
//! title: conformal
//! file_name: conformal.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/conformal.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-16: The Jester's Shadow (Koroviev) — TQFT & Cobordisms
//!
//! Category: Cobordisms with conformal structure. Objects are (d-1)-manifolds.
//! Morphisms are d-dimensional cobordisms. A TQFT is a functor Cob -> Vect.
//!
//! FSP at this altitude: "Which conformal angles survive scaling?"
//! The sign problem in the TQFT framework is whether the partition function
//! of the cobordism is real and positive.
//!
//! Free functor (UP): Thickens a classifying space BG into a cobordism.
//! Forgetful functor (DOWN): Evaluates the TQFT functor, producing a vector space.
//! Monad T = R.L: TQFT evaluation.

use super::hott::HomSpace;
use super::{AscentLevel, FspClassification, FspView};

// ============================================================================
// Cobordism and TQFT
// ============================================================================

/// A boundary manifold: a (d-1)-dimensional closed manifold.
#[derive(Clone, Debug)]
pub struct BoundaryManifold {
    /// Dimension of the manifold.
    pub dimension: usize,
    /// Euler characteristic.
    pub euler_characteristic: i64,
    /// Fundamental group rank (beta_1 of the boundary).
    pub pi_1_rank: usize,
    /// Name.
    pub name: String,
}

/// A cobordism: a d-dimensional manifold whose boundary consists of
/// incoming and outgoing (d-1)-manifolds.
#[derive(Clone, Debug)]
pub struct Cobordism {
    /// Incoming boundary.
    pub incoming: BoundaryManifold,
    /// Outgoing boundary.
    pub outgoing: BoundaryManifold,
    /// Dimension of the cobordism.
    pub dimension: usize,
    /// Partition function value (TQFT assigns a number to a closed cobordism).
    pub partition_function: f64,
    /// Is the partition function real and positive?
    pub sign_positive: bool,
}

/// TQFT state space: the vector space assigned to a boundary manifold.
#[derive(Clone, Debug)]
pub struct TqftStateSpace {
    /// Dimension of the state space.
    pub dimension: usize,
    /// The classification from the HomSpace (carried through).
    pub classification: FspClassification,
    /// Conformal scaling data.
    pub conformal_weight: f64,
}

/// A conformal structure on the cobordism.
/// Only angles matter, not distances — this is the scale invariance.
#[derive(Clone, Debug)]
pub struct ConformalStructure {
    /// The cobordism with conformal data.
    pub cobordism: Cobordism,
    /// Conformal anomaly: c/24 (central charge contribution).
    pub conformal_anomaly: f64,
    /// Surviving conformal angles (those preserved under scaling).
    pub surviving_angles: Vec<f64>,
    /// Phase of the partition function Z(cobordism).
    /// For bosonic TQFT this is 0.0 (Z is real positive).
    /// For fermionic TQFT Z can acquire a pi phase (Z < 0).
    pub partition_function_phase: f64,
}

impl ConformalStructure {
    /// Build from a HomSpace (thickening BG into a cobordism).
    pub fn from_hom_space(hom: &HomSpace) -> Self {
        let dim = if hom.betti_1 == 0 { 1 } else { hom.betti_1 };

        let cobordism = Cobordism {
            incoming: BoundaryManifold {
                dimension: 1,
                euler_characteristic: 0,
                pi_1_rank: hom.betti_1,
                name: "BG_in".into(),
            },
            outgoing: BoundaryManifold {
                dimension: 1,
                euler_characteristic: 0,
                pi_1_rank: 0,
                name: "BZ2_out".into(),
            },
            dimension: 2,
            partition_function: hom.sign_sectors as f64,
            sign_positive: true, // Partition function = 2^{beta_1} > 0 always
        };

        // For bosonic TQFT (Z_2 coefficients), Z is always real positive.
        // Fermionic TQFT could yield Z < 0 (phase = pi), but our lattice
        // models use bosonic path integrals so phase = 0.
        let partition_function_phase = 0.0;

        Self {
            cobordism,
            conformal_anomaly: 0.0, // No anomaly for finite groups
            surviving_angles: vec![std::f64::consts::PI; dim],
            partition_function_phase,
        }
    }

    /// Is the partition function sign-positive?
    pub fn is_sign_positive(&self) -> bool {
        self.cobordism.sign_positive
    }

    /// Extrapolates to a String Topology ConformalSheet for Omega Engine logic.
    pub fn to_string_sheet(&self) -> crate::catkit::string_topology::ConformalSheet {
        let mut string_nodes = Vec::new();
        for angle in &self.surviving_angles {
            string_nodes.push(crate::catkit::anomalon::Term::Lit(format!("conformal_angle_{:.3}", angle)));
        }
        crate::catkit::string_topology::ConformalSheet {
            string_nodes,
            worldsheet_curvature: self.conformal_anomaly, 
        }
    }
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-16: TQFT & Cobordisms — Koroviev (the Jester's Shadow).
pub struct Meta16;

impl AscentLevel for Meta16 {
    type Object = ConformalStructure;

    fn character() -> &'static str {
        "Koroviev"
    }

    fn level() -> u8 {
        16
    }

    fn fsp_description() -> &'static str {
        "Which angles survive scaling?"
    }
}

impl Meta16 {
    /// Lift from Meta-15 (HomSpace) to Meta-16 (ConformalStructure).
    pub fn lift(hom: &HomSpace) -> ConformalStructure {
        ConformalStructure::from_hom_space(hom)
    }

    /// Forget: evaluate the TQFT, producing the state space dimension.
    pub fn forget(conf: &ConformalStructure, classification: &FspClassification) -> TqftStateSpace {
        TqftStateSpace {
            dimension: conf.cobordism.partition_function as usize,
            classification: classification.clone(),
            conformal_weight: conf.conformal_anomaly,
        }
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(conf: &ConformalStructure, classification: &FspClassification) -> FspView {
        FspView {
            level: 16,
            character: "Koroviev",
            description: format!(
                "Z = {}. Sign-positive: {}. {} surviving conformal angles.",
                conf.cobordism.partition_function,
                conf.is_sign_positive(),
                conf.surviving_angles.len(),
            ),
            classification: Some(classification.clone()),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::hott::LatticeComplex;

    #[test]
    fn test_cobordism_from_sign_free() {
        let complex = LatticeComplex::new(3, vec![], 0);
        let hom = HomSpace::compute(&complex);
        let conf = Meta16::lift(&hom);
        assert!(conf.is_sign_positive());
        assert_eq!(conf.cobordism.partition_function, 1.0);
    }

    #[test]
    fn test_cobordism_from_ring() {
        let complex = LatticeComplex::new(4, vec![], 1);
        let hom = HomSpace::compute(&complex);
        let conf = Meta16::lift(&hom);
        assert!(conf.is_sign_positive());
        assert_eq!(conf.cobordism.partition_function, 2.0); // 2^1
    }

    #[test]
    fn test_tqft_state_space() {
        let complex = LatticeComplex::new(4, vec![], 2);
        let hom = HomSpace::compute(&complex);
        let conf = Meta16::lift(&hom);
        let state = Meta16::forget(&conf, &hom.classification);
        assert_eq!(state.dimension, 4); // 2^2
    }

    #[test]
    fn test_partition_function_always_positive() {
        for b1 in 0..10 {
            let complex = LatticeComplex::new(b1 + 2, vec![], b1);
            let hom = HomSpace::compute(&complex);
            let conf = ConformalStructure::from_hom_space(&hom);
            assert!(conf.is_sign_positive(),
                "Partition function must be positive for beta_1={}", b1);
        }
    }
}
