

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
