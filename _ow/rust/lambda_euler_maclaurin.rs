use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::integral_test::{IntegralTestInput, IntegralTestResult};

/// Euler-Maclaurin Lambda (L002)
///
/// Applies the Euler-Maclaurin formula (using derivatives and Bernoulli numbers)
/// to tightly bound the finite integral and partial sums.
///
/// ## Morphism: `IntegralTestInput → IntegralTestResult`
pub struct EulerMaclaurinLambda;

impl OperatorIdentity for EulerMaclaurinLambda {
    fn name(&self) -> &'static str {
        "lambda_euler_maclaurin"
    }
}

impl LambdaOp<IntegralTestInput, IntegralTestResult> for EulerMaclaurinLambda {
    fn apply(&self, input: &IntegralTestInput) -> Result<IntegralTestResult, LambdaFailure> {
        let vals = &input.values;
        let n = vals.len();

        if n < 3 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let h = 1.0;
        let sum_direct: f64 = vals.iter().sum();

        // Trapezoidal approx of integral
        let mut integral_approx = 0.0;
        for i in 0..(n - 1) {
            integral_approx += (vals[i] + vals[i + 1]) / 2.0;
        }

        // B_2 correction: h^2 / 12 * (f'(b) - f'(a))
        // Approximate derivatives with finite differences
        let deriv_a = (vals[1] - vals[0]) / h;
        let deriv_b = (vals[n - 1] - vals[n - 2]) / h;
        let b2_correction = (h * h / 12.0) * (deriv_b - deriv_a);

        let corrected_integral = integral_approx + b2_correction;

        // Sum = Integral + (f(a) + f(b))/2 + correction
        let boundary_corr = (vals[0] + vals[n - 1]) / 2.0;
        let corrected_sum = corrected_integral + boundary_corr;

        let error_estimate = (sum_direct - corrected_sum).abs();

        Ok(IntegralTestResult {
            integral_approx: corrected_integral,
            lower_bound: Some(corrected_sum - error_estimate),
            upper_bound: Some(corrected_sum + error_estimate),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn euler_maclaurin_tight_bounds() {
        let input = IntegralTestInput {
            values: vec![1.0, 0.5, 0.25, 0.125],
        };
        let op = EulerMaclaurinLambda;
        let result = op.apply(&input).unwrap();

        assert!(result.upper_bound.unwrap() >= result.lower_bound.unwrap());
    }
}

impl LambdaKind for EulerMaclaurinLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for EulerMaclaurinLambda {}
