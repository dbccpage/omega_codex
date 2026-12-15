use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::power_series::{ConvergenceResult, PowerSeriesInput};

/// Root Test Lambda (L001)
///
/// Computes `L = \limsup |a_n|^{1/n}` for a coefficient sequence `{a_n}`.
/// The radius of convergence is `R = 1/L`.
///
/// ## Morphism: `PowerSeriesInput → ConvergenceResult`
///
/// - Structure-preserving: input sequence structure is read, not mutated
/// - Φ-non-increasing: pure scalar extraction from sequence data
pub struct RootTestLambda;

impl OperatorIdentity for RootTestLambda {
    fn name(&self) -> &'static str {
        "lambda_root_test"
    }
}

impl LambdaOp<PowerSeriesInput, ConvergenceResult> for RootTestLambda {
    fn apply(&self, input: &PowerSeriesInput) -> Result<ConvergenceResult, LambdaFailure> {
        let coeffs = &input.coefficients;

        // Guard: need at least 2 coefficients
        (coeffs.len() >= 2)
            .then_some(())
            .ok_or(LambdaFailure::UndefinedTransformation)?;

        let roots: Vec<f64> = coeffs
            .iter()
            .enumerate()
            .skip(1)
            .filter_map(|(n, &a)| {
                let abs_a = a.abs();
                if abs_a > 0.0 {
                    Some(abs_a.powf(1.0 / n as f64))
                } else {
                    Some(0.0)
                }
            })
            .collect();

        if roots.is_empty() {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        // We estimate limsup using the maximum over the sample
        let limit_superior = roots.iter().fold(0.0, |acc: f64, &r| acc.max(r));

        let radius = if limit_superior < f64::EPSILON {
            f64::INFINITY
        } else {
            1.0 / limit_superior
        };

        Ok(ConvergenceResult {
            radius,
            converges: radius > 0.0 && radius.is_finite() || radius.is_infinite(),
            ratio_limit: limit_superior,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_test_geometric() {
        let input = PowerSeriesInput {
            coefficients: (0..20).map(|n| 0.5_f64.powi(n)).collect(),
        };
        let op = RootTestLambda;
        let result = op.apply(&input).unwrap();
        assert!((result.ratio_limit - 0.5).abs() < 1e-10);
        assert!((result.radius - 2.0).abs() < 1e-10);
    }
}

impl LambdaKind for RootTestLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for RootTestLambda {}
