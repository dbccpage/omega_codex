// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__lambdas__lambda_ratio_test.rs bytes=3690 sha256=16d722116bd82d332af66507a38d114b4389beef1d6393277f2b69008e766d3e
use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::power_series::{ConvergenceResult, PowerSeriesInput};

/// Ratio Test Lambda (L001)
///
/// Computes `L = lim |a_{n+1} / a_n|` for a coefficient sequence `{a_n}`.
/// The radius of convergence is `R = 1/L`.
///
/// ## Morphism: `PowerSeriesInput → ConvergenceResult`
///
/// - Structure-preserving: input sequence structure is read, not mutated
/// - Φ-non-increasing: pure scalar extraction from sequence data
pub struct RatioTestLambda;

impl OperatorIdentity for RatioTestLambda {
    fn name(&self) -> &'static str {
        "lambda_ratio_test"
    }
}

impl LambdaOp<PowerSeriesInput, ConvergenceResult> for RatioTestLambda {
    fn apply(&self, input: &PowerSeriesInput) -> Result<ConvergenceResult, LambdaFailure> {
        let coeffs = &input.coefficients;

        // Guard: need at least 2 coefficients to compute a ratio
        (coeffs.len() >= 2)
            .then_some(())
            .ok_or(LambdaFailure::UndefinedTransformation)?;

        // Compute successive ratios |a_{n+1}/a_n|, filtering zero denominators
        let ratios: Vec<f64> = coeffs
            .windows(2)
            .filter_map(|w| {
                let denom = w[0].abs();
                (denom > f64::EPSILON).then(|| w[1].abs() / denom)
            })
            .collect();

        // If all denominators were zero, the ratio test is inconclusive
        ratios
            .last()
            .copied()
            .ok_or(LambdaFailure::UndefinedTransformation)
            .map(|ratio_limit| {
                let radius = match ratio_limit.abs() < f64::EPSILON {
                    true => f64::INFINITY,
                    false => 1.0 / ratio_limit,
                };
                ConvergenceResult {
                    radius,
                    converges: radius > 0.0 && radius.is_finite() || radius.is_infinite(),
                    ratio_limit,
                }
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn geometric_series_ratio() {
        // a_n = (1/2)^n → L = 1/2, R = 2
        let input = PowerSeriesInput {
            coefficients: (0..20).map(|n| 0.5_f64.powi(n)).collect(),
        };
        let op = RatioTestLambda;
        let result = op.apply(&input).expect("Must succeed on geometric series");
        assert!(
            (result.ratio_limit - 0.5).abs() < 1e-10,
            "Ratio limit should be 0.5"
        );
        assert!((result.radius - 2.0).abs() < 1e-10, "Radius should be 2.0");
        assert!(result.converges);
    }

    #[test]
    fn deterministic() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 0.5, 0.25, 0.125],
        };
        let op = RatioTestLambda;
        let r1 = op.apply(&input).unwrap();
        let r2 = op.apply(&input).unwrap();
        assert_eq!(r1, r2, "Lambda must be deterministic");
    }

    #[test]
    fn rejects_single_coefficient() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0],
        };
        let op = RatioTestLambda;
        assert!(
            op.apply(&input).is_err(),
            "Must reject sequence too short for ratio test"
        );
    }
}

impl LambdaKind for RatioTestLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for RatioTestLambda {}
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__lambdas__lambda_ratio_test.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__lambdas__lambda_ratio_test.rs bytes=1562 sha256=9001efcaabc46e029f7f8661495dfdea5dc56da812dee7aeeb8725e1fab746d0
use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, ContractDetails, ContractInstance, Guarantee, LambdaDetails,
    LambdaParameterConstraint, Prohibition, SubjectKind,
};

pub const RATIO_TEST_LAMBDA_CONTRACT: ContractInstance = ContractInstance {
    id: "C_LAMBDA_RATIO_TEST_001",
    name: "RatioTestLambda",
    subject_kind: SubjectKind::Lambda,

    boundary: Boundary::DomainCodomain {
        domain: "PowerSeriesInput (coefficient sequence)",
        codomain: "ConvergenceResult (radius, converges, ratio_limit)",
    },

    schema_ref: None,
    implementation_ref:
        "crate::obstruction_engine::operators::lambdas::lambda_ratio_test::RatioTestLambda",

    guarantees: &[
        Guarantee::Deterministic,
        Guarantee::Pure,
        Guarantee::PhiNonIncreasing,
    ],

    prohibitions: &[
        Prohibition::NoSearch,
        Prohibition::NoMutation,
        Prohibition::NoHiddenState,
        Prohibition::NoRuntimeExecution,
        Prohibition::NoExternalEffects,
        Prohibition::NoHeuristics,
        Prohibition::NoTraversal,
        Prohibition::NoOptimization,
    ],

    admissibility: Admissibility {
        explicit: true,
        hidden_state_forbidden: true,
        mixed_roles_forbidden: true,
        domain_restricted: true,
        parameter_restricted: false,
    },
    details: ContractDetails::Lambda(LambdaDetails {
        parameter_constraints: &[LambdaParameterConstraint::PreservesFiberDimension],
    }),
};
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__lambdas__lambda_ratio_test.rs
