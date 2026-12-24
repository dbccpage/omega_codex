use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::power_series::{ConvergenceResult, PowerSeriesInput};

/// Cauchy-Hadamard Lambda (L001)
///
/// Essentially identical to the root test in its core formula `1 / \limsup |a_n|^{1/n}`,
/// but conceptually represents the absolute theorem bounding the analytic disk.
///
/// ## Morphism: `PowerSeriesInput → ConvergenceResult`
pub struct CauchyHadamardLambda;

impl OperatorIdentity for CauchyHadamardLambda {
    fn name(&self) -> &'static str {
        "lambda_cauchy_hadamard"
    }
}

impl LambdaOp<PowerSeriesInput, ConvergenceResult> for CauchyHadamardLambda {
    fn apply(&self, input: &PowerSeriesInput) -> Result<ConvergenceResult, LambdaFailure> {
        let coeffs = &input.coefficients;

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
    fn cauchy_hadamard_test() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 1.0, 1.0, 1.0, 1.0],
        };
        let op = CauchyHadamardLambda;
        let result = op.apply(&input).unwrap();
        assert!((result.radius - 1.0).abs() < 1e-10);
    }
}

impl LambdaKind for CauchyHadamardLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for CauchyHadamardLambda {}
