use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::integral_test::{IntegralTestInput, IntegralTestResult};

/// Integral Comparison Lambda (L002)
///
/// Computes Riemann-like bounds over the input sequence `a_n` to establish convergence
/// and partial sum bounds.
///
/// ## Morphism: `IntegralTestInput → IntegralTestResult`
pub struct IntegralComparisonLambda;

impl OperatorIdentity for IntegralComparisonLambda {
    fn name(&self) -> &'static str {
        "lambda_integral_comparison"
    }
}

impl LambdaOp<IntegralTestInput, IntegralTestResult> for IntegralComparisonLambda {
    fn apply(&self, input: &IntegralTestInput) -> Result<IntegralTestResult, LambdaFailure> {
        let vals = &input.values;

        if vals.len() < 2 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let mut integral_approx = 0.0;
        let mut partial_sum_upper = vals[0];
        let mut partial_sum_lower = vals[0];

        // For decreasing functions, \int_k^{k+1} f(x)dx \le f(k)
        // \int_k^{k+1} f(x)dx \ge f(k+1)
        for k in 0..(vals.len() - 1) {
            let a_k = vals[k];
            let a_k1 = vals[k + 1];

            // Left Riemann sum approximation
            integral_approx += a_k;

            partial_sum_upper += a_k;
            partial_sum_lower += a_k1;
        }

        Ok(IntegralTestResult {
            integral_approx,
            lower_bound: Some(partial_sum_lower),
            upper_bound: Some(partial_sum_upper),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integral_comparison_bounds() {
        let input = IntegralTestInput {
            values: vec![1.0, 0.5, 0.25, 0.125],
        };
        let op = IntegralComparisonLambda;
        let result = op.apply(&input).unwrap();

        assert!(result.upper_bound.unwrap() > result.lower_bound.unwrap());
        assert!((result.integral_approx - 1.75).abs() < 1e-10);
    }
}

impl LambdaKind for IntegralComparisonLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for IntegralComparisonLambda {}
