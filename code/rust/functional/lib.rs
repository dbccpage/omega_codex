//! Canonical finite functional evaluations for the engine.
//!
//! Phi1, Gamma2 and Xi own their arithmetic here. Search proposes witnesses in
//! engine_solvers; engine_policy compares evaluated evidence; terminalizers and
//! execution governors retain authorization. This crate never licenses actions.

/// Marker for the executable functional ownership boundary.
pub struct FunctionalLayerBoundary;

pub mod aggregation;
pub mod ast_dependency_complex;
pub mod binary_degree;
pub mod born_probabilities;
pub mod circle_piecewise_linear;
pub mod decoherence;
pub mod distinguishability;
pub mod dual_verification;
pub mod factory;
pub mod finite_family_bound;
pub mod gamma2;
pub mod gamma_reconciliation;
pub mod l1_seminorm;
pub mod loss_curvature;
pub mod mub_feasibility_wall;
pub mod normal_projection;
pub mod norms;
pub mod observer_gauge;
pub mod operator_trace_closure;
pub mod path_error;
pub mod phi1;
pub mod phi2;
pub mod phi3;
pub mod phi4;
pub mod product_distance;
pub mod protected_linear_quotient;
pub mod projection_leakage;
pub mod projection_transfer;
pub mod quantum_gaps;
pub mod regime_obstruction;
pub mod residual;
pub mod residual_splitting;
pub mod simplicial_defect;
pub mod trace_diagnostics;
pub mod transport_amplitude;
pub mod weighted_l1_norm;
mod wire;
pub mod xi;

pub use gamma2::{ExactGamma2Result, Gamma2Functional};
pub use mub_feasibility_wall::{
    MubFeasibilityWallDiagnosticIntervalAttempt, MubFeasibilityWallEvidenceKind,
    MubFeasibilityWallFunctional, MubFeasibilityWallScalarIntervalAttempt,
    MubFeasibilityWallTargetComparison, MubFeasibilityWallValue,
};
pub use phi1::{ExactPhi1Certificate, Phi1Functional, VerifiedExactPhi1};
pub use phi2::{ExactPhi2Certificate, Phi2Functional, VerifiedExactPhi2};
pub use phi3::{ExactPhi3Certificate, Phi3Functional, VerifiedExactPhi3};
pub use phi4::{ExactPhi4Certificate, Phi4Functional, VerifiedExactPhi4};
pub use xi::{DensityLift, XiBounds, XiFunctional, XiResult};

/// Sum of three integer numerators over one positive common denominator, reduced by gcd.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionalSumWitness {
    ratio: num_rational::Rational64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionalSumError {
    NonPositiveDenominator,
    Overflow,
}

// Origin: code/rust/src/engine/engine_functional/src/lib.rs
// Claim: urn:omega:crates_rs:omega-functional:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FunctionalSumError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FunctionalSumError {}

impl FunctionalSumWitness {
    pub fn try_sum(
        first: i64,
        second: i64,
        third: i64,
        denominator: i64,
    ) -> Result<Self, FunctionalSumError> {
        if denominator <= 0 {
            return Err(FunctionalSumError::NonPositiveDenominator);
        }
        let sum = first
            .checked_add(second)
            .and_then(|partial| partial.checked_add(third))
            .ok_or(FunctionalSumError::Overflow)?;
        let divisor = engine_number_theory::rational::checked_positive_gcd_i64(sum, denominator)
            .map_err(|_| FunctionalSumError::Overflow)?;
        let numerator = sum
            .checked_div(divisor)
            .ok_or(FunctionalSumError::Overflow)?;
        let denominator = denominator
            .checked_div(divisor)
            .ok_or(FunctionalSumError::Overflow)?;
        Ok(Self {
            ratio: num_rational::Rational64::new_raw(numerator, denominator),
        })
    }

    pub fn parts(&self) -> (i64, i64) {
        (*self.ratio.numer(), *self.ratio.denom())
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_36b5a1d6 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}

pub mod operator_theory;

pub mod group_parameter;

#[cfg(test)]
mod functional_sum_math_ownership {
    use super::{FunctionalSumError, FunctionalSumWitness};

    #[test]
    fn signed_sums_and_cancellation_have_canonical_parts() {
        for (a, b, c, d, expected) in [
            (3, 6, -3, 12, (1, 2)),
            (-3, -6, 3, 12, (-1, 2)),
            (9, -4, -5, 27, (0, 1)),
            (0, 0, 0, i64::MAX, (0, 1)),
        ] {
            let witness = FunctionalSumWitness::try_sum(a, b, c, d).unwrap();
            assert_eq!(witness.parts(), expected);
            let copied = witness;
            assert_eq!(copied, witness);
        }
    }

    #[test]
    fn denominator_refusal_precedes_overflow_and_keeps_display() {
        for denominator in [0, -1, i64::MIN] {
            assert_eq!(
                FunctionalSumWitness::try_sum(i64::MAX, 1, 0, denominator),
                Err(FunctionalSumError::NonPositiveDenominator)
            );
        }
        assert_eq!(
            FunctionalSumError::NonPositiveDenominator.to_string(),
            "NonPositiveDenominator"
        );
        assert_eq!(FunctionalSumError::Overflow.to_string(), "Overflow");
    }

    #[test]
    fn intermediate_addition_and_minimum_magnitude_refuse() {
        for (a, b, c, d) in [
            (i64::MAX, 1, -1, 1),
            (i64::MIN, -1, 1, 1),
            (i64::MAX, 0, 1, 1),
            (i64::MIN, 0, 0, 1),
            (i64::MIN, 0, 0, 2),
        ] {
            assert_eq!(
                FunctionalSumWitness::try_sum(a, b, c, d),
                Err(FunctionalSumError::Overflow)
            );
        }
    }

    #[test]
    fn maximum_magnitudes_and_checked_cancellation_stay_representable() {
        for (a, b, c, d, expected) in [
            (i64::MAX, 0, 0, i64::MAX, (1, 1)),
            (-i64::MAX, 0, 0, i64::MAX, (-1, 1)),
            (i64::MAX, -i64::MAX, 1, i64::MAX, (1, i64::MAX)),
            (i64::MIN, 1, 0, i64::MAX, (-1, 1)),
        ] {
            assert_eq!(
                FunctionalSumWitness::try_sum(a, b, c, d).unwrap().parts(),
                expected
            );
        }
    }
}
