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
