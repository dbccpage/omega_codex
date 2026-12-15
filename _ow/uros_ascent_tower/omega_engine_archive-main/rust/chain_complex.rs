// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__chain_complex.rs bytes=5641 sha256=62203711df2cca43691f747f7463b38f50896925df8c2c77013cd2640d243b53
// --- yaml
// title: chain_complex
// file_name: chain_complex.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l028/chain_complex.rs
// status: Goo
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # Chain Complex — Structural d²=0 Enforcement
//!
//! Per the Professor's audit (Project Aegis §4):
//!
//! > "The routing table is a list, not a chain complex. To enforce d²=0
//! >  structurally, encode boundary maps between tiers."
//!
//! This module provides a `ChainComplex` that wraps the UROS tier routing
//! and proves at compile time (via the type system) and at initialization
//! (via runtime assertions) that consecutive boundary maps compose to zero.
//!
//! ## Type Deduplication (Ontology Lift)
//!
//! The canonical definitions have been moved to:
//! `crate::ascent::theory::ontology::chain_complex_types`
//!
//! This module re-exports the types with backward-compatible aliases:
//! - `ChainComplex` = `OrdinalChainComplex`
//! - `BoundaryMap`, `MorphismType`, `ExactnessViolation` (direct re-exports)
//!
//! ## Mathematical Foundation
//!
//! A chain complex is a sequence of abelian groups (or modules) connected
//! by boundary maps:
//!
//!   C_n → C_{n-1} → C_{n-2} → ...
//!
//! such that d_{n-1} ∘ d_n = 0 for all n (the fundamental invariant).
//!
//! In our routing context:
//! - Each tier is a "chain group" C_n
//! - The morphism routing between tiers is a boundary map d_n
//! - The codomain of d_n must equal the domain of d_{n-1}
//! - Composing two consecutive maps yields the zero morphism

// Re-export canonical types from ontology
pub use crate::ascent::theory::ontology::chain_complex_types::{
    BoundaryMap, ExactnessViolation, MorphismType, OrdinalChainComplex,
};

/// Backward-compatible alias for `OrdinalChainComplex`.
///
/// This type represents a chain complex over the UROS tier structure,
/// enforcing the fundamental invariant: d² = 0.
pub type ChainComplex = OrdinalChainComplex;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_chain_complex() {
        // Tier 1 → Tier 2 → Tier 3 (valid chain)
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 3,
                lambda_ranges: vec![(11, 20)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 3,
                target_tier: 4,
                lambda_ranges: vec![(21, 30)],
                morphism_type: MorphismType::Verify,
            },
        ];

        let complex = ChainComplex::new(boundaries);
        assert!(
            complex.is_ok(),
            "Valid chain complex should construct successfully"
        );
        let c = complex.unwrap();
        assert_eq!(c.len(), 3);
        assert_eq!(c.max_tier(), 4);
        assert_eq!(c.coboundary_norm(1), 0);
    }

    #[test]
    fn test_circular_routing_detected() {
        // Tier 1 → Tier 2 → Tier 1 with same morphism type = d²≠0
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 1,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
        ];

        let result = ChainComplex::new(boundaries);
        assert!(
            result.is_err(),
            "Circular routing should be detected as d²≠0"
        );
        let err = result.unwrap_err();
        assert!(err.description.contains("Circular routing"));
    }

    #[test]
    fn test_empty_complex() {
        let complex = ChainComplex::new(vec![]);
        assert!(complex.is_ok());
        assert!(complex.unwrap().is_empty());
    }

    #[test]
    fn test_different_morphism_types_allowed() {
        // Tier 1 → Tier 2 → Tier 1 but different morphism types = OK
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 1,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Verify, // Different type
            },
        ];

        let result = ChainComplex::new(boundaries);
        assert!(
            result.is_ok(),
            "Different morphism types should not trigger d²≠0"
        );
    }

    #[test]
    fn test_coboundary_norm_zero_for_valid() {
        let boundaries = vec![BoundaryMap {
            source_tier: 1,
            target_tier: 2,
            lambda_ranges: vec![(1, 7)],
            morphism_type: MorphismType::Compute,
        }];
        let c = ChainComplex::new(boundaries).unwrap();
        assert_eq!(
            c.coboundary_norm(1),
            0,
            "l1 coboundary norm must be 0 for valid complex"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__chain_complex.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__chain_complex.rs bytes=4794 sha256=27ac58c4ff0260c9ac75fb5cffb533ff83d23fe18bbc4b1352cbf0182f3917c5
// Chain Complex — Layer 3 of the algebra tower.
//
// A chain complex is a sequence of modules connected by differentials
// satisfying d² = 0. This is the foundation of homological algebra.

use crate::obstruction_engine::algebra::linear::module::{Graded, Module};
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// Chain Complex
// ============================================================================

/// A chain complex over a ring R.
///
/// Law: d(d(x)) must be zero for all elements x.
pub trait ChainComplex<R: Ring> {
    type Element: Module<R> + Graded;

    /// The differential: d: C_n → C_{n-1}.
    fn differential(&self, x: &Self::Element) -> Self::Element;

    /// Law witness: d² = 0.
    fn check_d_squared_zero(&self, x: &Self::Element) -> bool {
        self.differential(&self.differential(x)).is_zero_mod()
    }
}

/// A cochain complex (differential increases degree).
pub trait CochainComplex<R: Ring> {
    type Element: Module<R> + Graded;

    /// The coboundary: δ: C^n → C^{n+1}.
    fn coboundary(&self, x: &Self::Element) -> Self::Element;

    /// Law witness: δ² = 0.
    fn check_delta_squared_zero(&self, x: &Self::Element) -> bool {
        self.coboundary(&self.coboundary(x)).is_zero_mod()
    }
}

// ============================================================================
// Homology / Cohomology class types (opaque wrappers)
// ============================================================================

/// A homology class: an element of ker(d) / im(d).
#[derive(Debug, Clone, PartialEq)]
pub struct HomologyClass<E> {
    pub representative: E,
    pub degree: i32,
}

/// A cohomology class: an element of ker(δ) / im(δ).
#[derive(Debug, Clone, PartialEq)]
pub struct CohomologyClass<E> {
    pub representative: E,
    pub degree: i32,
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial chain complex: d = 0 everywhere
    #[derive(Clone)]
    struct TrivialComplex;

    #[derive(Clone, Debug, PartialEq)]
    struct TrivialElement {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for TrivialElement {
        fn zero_module() -> Self {
            TrivialElement { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            TrivialElement {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            TrivialElement {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            TrivialElement {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for TrivialElement {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    impl ChainComplex<i64> for TrivialComplex {
        type Element = TrivialElement;
        fn differential(&self, _x: &Self::Element) -> Self::Element {
            TrivialElement::zero_module()
        }
    }

    // Broken chain complex: d² ≠ 0
    struct BrokenComplex;

    impl ChainComplex<i64> for BrokenComplex {
        type Element = TrivialElement;
        fn differential(&self, x: &Self::Element) -> Self::Element {
            // d(x) = x itself, so d²(x) = d(x) = x ≠ 0 for nonzero x
            x.clone()
        }
    }

    #[test]
    fn trivial_complex_d_squared_zero() {
        let cx = TrivialComplex;
        let x = TrivialElement { value: 42, deg: 2 };
        assert!(cx.check_d_squared_zero(&x));
    }

    #[test]
    fn trivial_complex_differential_is_zero() {
        let cx = TrivialComplex;
        let x = TrivialElement { value: 7, deg: 1 };
        assert!(cx.differential(&x).is_zero_mod());
    }

    #[test]
    fn check_d_squared_zero_false_for_broken_complex() {
        let cx = BrokenComplex;
        let x = TrivialElement { value: 5, deg: 1 };
        assert!(!cx.check_d_squared_zero(&x));
    }

    #[test]
    fn homology_class_clone_and_eq_roundtrip() {
        let cls = HomologyClass {
            representative: TrivialElement { value: 5, deg: 1 },
            degree: 1,
        };
        let cls2 = cls.clone();
        assert_eq!(cls, cls2);
    }

    #[test]
    fn cohomology_class_clone_and_eq_roundtrip() {
        let cls = CohomologyClass {
            representative: TrivialElement { value: 3, deg: 2 },
            degree: 2,
        };
        let cls2 = cls.clone();
        assert_eq!(cls, cls2);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__chain_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chain_complex.rs bytes=3530 sha256=7d73b8624e88707d1954daffd05db57dac63916667f051831871b9930e6bfe7e


pub use crate::ascent::theory::ontology::chain_complex_types::{
    BoundaryMap, ExactnessViolation, MorphismType, OrdinalChainComplex,
};

pub type ChainComplex = OrdinalChainComplex;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_chain_complex() {
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 3,
                lambda_ranges: vec![(11, 20)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 3,
                target_tier: 4,
                lambda_ranges: vec![(21, 30)],
                morphism_type: MorphismType::Verify,
            },
        ];

        let complex = ChainComplex::new(boundaries);
        assert!(
            complex.is_ok(),
            "Valid chain complex should construct successfully"
        );
        let c = complex.unwrap();
        assert_eq!(c.len(), 3);
        assert_eq!(c.max_tier(), 4);
        assert_eq!(c.coboundary_norm(1), 0);
    }

    #[test]
    fn test_circular_routing_detected() {
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 1,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
        ];

        let result = ChainComplex::new(boundaries);
        assert!(
            result.is_err(),
            "Circular routing should be detected as d²≠0"
        );
        let err = result.unwrap_err();
        assert!(err.description.contains("Circular routing"));
    }

    #[test]
    fn test_empty_complex() {
        let complex = ChainComplex::new(vec![]);
        assert!(complex.is_ok());
        assert!(complex.unwrap().is_empty());
    }

    #[test]
    fn test_different_morphism_types_allowed() {
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 1,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Verify, // Different type
            },
        ];

        let result = ChainComplex::new(boundaries);
        assert!(
            result.is_ok(),
            "Different morphism types should not trigger d²≠0"
        );
    }

    #[test]
    fn test_coboundary_norm_zero_for_valid() {
        let boundaries = vec![BoundaryMap {
            source_tier: 1,
            target_tier: 2,
            lambda_ranges: vec![(1, 7)],
            morphism_type: MorphismType::Compute,
        }];
        let c = ChainComplex::new(boundaries).unwrap();
        assert_eq!(
            c.coboundary_norm(1),
            0,
            "l1 coboundary norm must be 0 for valid complex"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chain_complex.rs
