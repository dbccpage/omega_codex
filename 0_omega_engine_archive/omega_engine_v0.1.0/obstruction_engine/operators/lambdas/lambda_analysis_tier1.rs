use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::analysis_kernel::{
    AlternatingSeriesInput, AlternatingSeriesResult, DerivativeSamples1D, GrowthOrder,
    JacobianMatrix, ScalarFieldJet, ScalarFieldJetInput, ScalarSamples1D, SeriesComparisonInput,
    SeriesComparisonResult, VectorFieldJetInput,
};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;

pub struct DirectComparisonLambda;
pub struct LimitComparisonLambda;
pub struct BigOLambda;
pub struct LeibnizCriterionLambda;
pub struct AbelSummationLambda;
pub struct DerivativeLambda;
pub struct GradientLambda;
pub struct JacobianLambda;
pub struct HessianLambda;

impl OperatorIdentity for DirectComparisonLambda {
    fn name(&self) -> &'static str {
        "lambda_003_direct_comparison"
    }
}

impl LambdaKind for DirectComparisonLambda {}

impl LambdaOp<SeriesComparisonInput, SeriesComparisonResult> for DirectComparisonLambda {
    fn apply(
        &self,
        input: &SeriesComparisonInput,
    ) -> Result<SeriesComparisonResult, LambdaFailure> {
        validate_pair(&input.target, &input.reference)?;
        let dominated = input
            .target
            .iter()
            .zip(input.reference.iter())
            .all(|(a, b)| a.abs() <= b.abs() + f64::EPSILON);
        let ratio_tail = tail_ratio(&input.target, &input.reference)?;
        let growth_order = if dominated {
            GrowthOrder::TargetDominated
        } else {
            classify_growth(ratio_tail)
        };
        let target_converges = match (dominated, input.reference_converges) {
            (true, Some(true)) => Some(true),
            _ => None,
        };

        Ok(SeriesComparisonResult {
            ratio_tail,
            growth_order,
            target_converges,
            big_o_constant: dominated.then_some(1.0),
        })
    }
}

impl OperatorIdentity for LimitComparisonLambda {
    fn name(&self) -> &'static str {
        "lambda_003_limit_comparison"
    }
}

impl LambdaKind for LimitComparisonLambda {}

impl LambdaOp<SeriesComparisonInput, SeriesComparisonResult> for LimitComparisonLambda {
    fn apply(
        &self,
        input: &SeriesComparisonInput,
    ) -> Result<SeriesComparisonResult, LambdaFailure> {
        validate_pair(&input.target, &input.reference)?;
        let ratio_tail = tail_ratio(&input.target, &input.reference)?;
        let finite_positive = ratio_tail.is_finite() && ratio_tail > f64::EPSILON;
        let target_converges = finite_positive.then_some(()).and(input.reference_converges);

        Ok(SeriesComparisonResult {
            ratio_tail,
            growth_order: classify_growth(ratio_tail),
            target_converges,
            big_o_constant: finite_positive.then_some(ratio_tail * 1.05),
        })
    }
}

impl OperatorIdentity for BigOLambda {
    fn name(&self) -> &'static str {
        "lambda_003_big_o"
    }
}

impl LambdaKind for BigOLambda {}

impl LambdaOp<SeriesComparisonInput, SeriesComparisonResult> for BigOLambda {
    fn apply(
        &self,
        input: &SeriesComparisonInput,
    ) -> Result<SeriesComparisonResult, LambdaFailure> {
        validate_pair(&input.target, &input.reference)?;
        let ratios = finite_ratios(&input.target, &input.reference)?;
        let c = ratios.iter().fold(0.0_f64, |acc, ratio| acc.max(*ratio));
        let ratio_tail = tail_average(&ratios)?;

        Ok(SeriesComparisonResult {
            ratio_tail,
            growth_order: if c.is_finite() {
                GrowthOrder::TargetDominated
            } else {
                GrowthOrder::Incomparable
            },
            target_converges: input.reference_converges.filter(|converges| *converges),
            big_o_constant: c.is_finite().then_some(c),
        })
    }
}

impl OperatorIdentity for LeibnizCriterionLambda {
    fn name(&self) -> &'static str {
        "lambda_004_leibniz_criterion"
    }
}

impl LambdaKind for LeibnizCriterionLambda {}

impl LambdaOp<AlternatingSeriesInput, AlternatingSeriesResult> for LeibnizCriterionLambda {
    fn apply(
        &self,
        input: &AlternatingSeriesInput,
    ) -> Result<AlternatingSeriesResult, LambdaFailure> {
        validate_magnitudes(&input.magnitudes)?;
        let monotone_nonincreasing = input
            .magnitudes
            .windows(2)
            .all(|w| w[1] <= w[0] + f64::EPSILON);
        let tail = *input
            .magnitudes
            .last()
            .ok_or(LambdaFailure::UndefinedTransformation)?;
        let tends_to_zero = tail.abs() <= 1e-6 || tail.abs() <= input.magnitudes[0].abs() * 1e-3;
        let partial_sum = alternating_sum(&input.magnitudes);
        let converges_by_leibniz = monotone_nonincreasing && tends_to_zero;

        Ok(AlternatingSeriesResult {
            converges_by_leibniz,
            monotone_nonincreasing,
            tends_to_zero,
            partial_sum,
            remainder_bound: converges_by_leibniz.then_some(tail.abs()),
            abel_sums: Vec::new(),
        })
    }
}

impl OperatorIdentity for AbelSummationLambda {
    fn name(&self) -> &'static str {
        "lambda_004_abel_summation"
    }
}

impl LambdaKind for AbelSummationLambda {}

impl LambdaOp<AlternatingSeriesInput, AlternatingSeriesResult> for AbelSummationLambda {
    fn apply(
        &self,
        input: &AlternatingSeriesInput,
    ) -> Result<AlternatingSeriesResult, LambdaFailure> {
        validate_magnitudes(&input.magnitudes)?;
        let radii: [f64; 4] = [0.5, 0.75, 0.9, 0.99];
        let abel_sums = radii
            .iter()
            .map(|r| {
                input
                    .magnitudes
                    .iter()
                    .enumerate()
                    .map(|(n, b_n)| alternating_sign(n) * *b_n * (*r).powi(n as i32))
                    .sum()
            })
            .collect::<Vec<f64>>();
        let leibniz = LeibnizCriterionLambda.apply(input)?;

        Ok(AlternatingSeriesResult {
            abel_sums,
            ..leibniz
        })
    }
}

impl OperatorIdentity for DerivativeLambda {
    fn name(&self) -> &'static str {
        "lambda_005_derivative"
    }
}

impl LambdaKind for DerivativeLambda {}

impl LambdaOp<ScalarSamples1D, DerivativeSamples1D> for DerivativeLambda {
    fn apply(&self, input: &ScalarSamples1D) -> Result<DerivativeSamples1D, LambdaFailure> {
        validate_samples(input)?;
        let n = input.points.len();
        let mut first = vec![0.0; n];
        let mut second = vec![0.0; n];

        for i in 0..n {
            first[i] = if i == 0 {
                slope(input, 0, 1)?
            } else if i == n - 1 {
                slope(input, n - 2, n - 1)?
            } else {
                (input.values[i + 1] - input.values[i - 1])
                    / (input.points[i + 1] - input.points[i - 1])
            };
        }

        for i in 1..(n - 1) {
            let h_left = input.points[i] - input.points[i - 1];
            let h_right = input.points[i + 1] - input.points[i];
            let left = (input.values[i] - input.values[i - 1]) / h_left;
            let right = (input.values[i + 1] - input.values[i]) / h_right;
            second[i] = 2.0 * (right - left) / (h_left + h_right);
        }
        second[0] = second[1];
        second[n - 1] = second[n - 2];

        Ok(DerivativeSamples1D {
            points: input.points.clone(),
            first_derivative: first,
            second_derivative: second,
        })
    }
}

impl OperatorIdentity for GradientLambda {
    fn name(&self) -> &'static str {
        "lambda_005_gradient"
    }
}

impl LambdaKind for GradientLambda {}

impl LambdaOp<ScalarFieldJetInput, ScalarFieldJet> for GradientLambda {
    fn apply(&self, input: &ScalarFieldJetInput) -> Result<ScalarFieldJet, LambdaFailure> {
        validate_scalar_jet(input)?;
        let gradient = input
            .axis_plus
            .iter()
            .zip(input.axis_minus.iter())
            .map(|(plus, minus)| (plus - minus) / (2.0 * input.step))
            .collect::<Vec<f64>>();

        Ok(ScalarFieldJet {
            center: input.center.clone(),
            gradient,
            hessian_diagonal: Vec::new(),
        })
    }
}

impl OperatorIdentity for HessianLambda {
    fn name(&self) -> &'static str {
        "lambda_005_hessian"
    }
}

impl LambdaKind for HessianLambda {}

impl LambdaOp<ScalarFieldJetInput, ScalarFieldJet> for HessianLambda {
    fn apply(&self, input: &ScalarFieldJetInput) -> Result<ScalarFieldJet, LambdaFailure> {
        validate_scalar_jet(input)?;
        let gradient = GradientLambda.apply(input)?.gradient;
        let h2 = input.step * input.step;
        let hessian_diagonal = input
            .axis_plus
            .iter()
            .zip(input.axis_minus.iter())
            .map(|(plus, minus)| (plus - 2.0 * input.center_value + minus) / h2)
            .collect::<Vec<f64>>();

        Ok(ScalarFieldJet {
            center: input.center.clone(),
            gradient,
            hessian_diagonal,
        })
    }
}

impl OperatorIdentity for JacobianLambda {
    fn name(&self) -> &'static str {
        "lambda_005_jacobian"
    }
}

impl LambdaKind for JacobianLambda {}

impl LambdaOp<VectorFieldJetInput, JacobianMatrix> for JacobianLambda {
    fn apply(&self, input: &VectorFieldJetInput) -> Result<JacobianMatrix, LambdaFailure> {
        validate_vector_jet(input)?;
        let rows = input.axis_plus[0].len();
        let cols = input.dimensions;
        let mut entries = vec![vec![0.0; cols]; rows];

        for col in 0..cols {
            for (row, entry_row) in entries.iter_mut().enumerate() {
                entry_row[col] =
                    (input.axis_plus[col][row] - input.axis_minus[col][row]) / (2.0 * input.step);
            }
        }

        Ok(JacobianMatrix {
            rows,
            cols,
            entries,
        })
    }
}

fn validate_pair(target: &[f64], reference: &[f64]) -> Result<(), LambdaFailure> {
    if target.len() < 2 || target.len() != reference.len() {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    if target
        .iter()
        .chain(reference.iter())
        .any(|value| !value.is_finite())
    {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    Ok(())
}

fn finite_ratios(target: &[f64], reference: &[f64]) -> Result<Vec<f64>, LambdaFailure> {
    let ratios = target
        .iter()
        .zip(reference.iter())
        .filter_map(|(a, b)| (b.abs() > f64::EPSILON).then_some(a.abs() / b.abs()))
        .collect::<Vec<f64>>();
    (!ratios.is_empty())
        .then_some(ratios)
        .ok_or(LambdaFailure::UndefinedTransformation)
}

fn tail_ratio(target: &[f64], reference: &[f64]) -> Result<f64, LambdaFailure> {
    tail_average(&finite_ratios(target, reference)?)
}

fn tail_average(values: &[f64]) -> Result<f64, LambdaFailure> {
    let window = values.len().min(4);
    if window == 0 {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    Ok(values[values.len() - window..].iter().sum::<f64>() / window as f64)
}

fn classify_growth(ratio_tail: f64) -> GrowthOrder {
    if !ratio_tail.is_finite() {
        GrowthOrder::Incomparable
    } else if ratio_tail < 0.1 {
        GrowthOrder::TargetDominated
    } else if ratio_tail <= 10.0 {
        GrowthOrder::SameOrder
    } else {
        GrowthOrder::TargetDominates
    }
}

fn validate_magnitudes(magnitudes: &[f64]) -> Result<(), LambdaFailure> {
    if magnitudes.len() < 2 || magnitudes.iter().any(|x| !x.is_finite() || *x < 0.0) {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    Ok(())
}

fn alternating_sum(magnitudes: &[f64]) -> f64 {
    magnitudes
        .iter()
        .enumerate()
        .map(|(n, value)| alternating_sign(n) * value)
        .sum()
}

fn alternating_sign(n: usize) -> f64 {
    if n % 2 == 0 {
        1.0
    } else {
        -1.0
    }
}

fn validate_samples(input: &ScalarSamples1D) -> Result<(), LambdaFailure> {
    let n = input.points.len();
    if n < 3 || n != input.values.len() {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    if input
        .points
        .iter()
        .chain(input.values.iter())
        .any(|x| !x.is_finite())
    {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    if input.points.windows(2).any(|w| w[1] <= w[0]) {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    Ok(())
}

fn slope(input: &ScalarSamples1D, i: usize, j: usize) -> Result<f64, LambdaFailure> {
    let dx = input.points[j] - input.points[i];
    (dx.abs() > f64::EPSILON)
        .then_some((input.values[j] - input.values[i]) / dx)
        .ok_or(LambdaFailure::UndefinedTransformation)
}

fn validate_scalar_jet(input: &ScalarFieldJetInput) -> Result<(), LambdaFailure> {
    let n = input.center.len();
    if n == 0 || input.axis_plus.len() != n || input.axis_minus.len() != n || input.step <= 0.0 {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    if input
        .center
        .iter()
        .chain(input.axis_plus.iter())
        .chain(input.axis_minus.iter())
        .chain([input.step, input.center_value].iter())
        .any(|x| !x.is_finite())
    {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    Ok(())
}

fn validate_vector_jet(input: &VectorFieldJetInput) -> Result<(), LambdaFailure> {
    if input.dimensions == 0
        || input.axis_plus.len() != input.dimensions
        || input.axis_minus.len() != input.dimensions
        || input.step <= 0.0
    {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    let rows = input.axis_plus[0].len();
    if rows == 0 {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    let valid_shape = input
        .axis_plus
        .iter()
        .chain(input.axis_minus.iter())
        .all(|row| row.len() == rows && row.iter().all(|x| x.is_finite()));
    if !valid_shape {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_comparison_transfers_convergence() {
        let input = SeriesComparisonInput {
            target: (1..20).map(|n| 1.0 / (n as f64).powi(3)).collect(),
            reference: (1..20).map(|n| 1.0 / (n as f64).powi(2)).collect(),
            reference_converges: Some(true),
        };
        let result = DirectComparisonLambda.apply(&input).unwrap();
        assert_eq!(result.target_converges, Some(true));
        assert_eq!(result.growth_order, GrowthOrder::TargetDominated);
    }

    #[test]
    fn limit_comparison_detects_same_order() {
        let input = SeriesComparisonInput {
            target: (1..30).map(|n| 2.0 / n as f64).collect(),
            reference: (1..30).map(|n| 1.0 / n as f64).collect(),
            reference_converges: Some(false),
        };
        let result = LimitComparisonLambda.apply(&input).unwrap();
        assert_eq!(result.target_converges, Some(false));
        assert_eq!(result.growth_order, GrowthOrder::SameOrder);
        assert!((result.ratio_tail - 2.0).abs() < 1e-10);
    }

    #[test]
    fn leibniz_criterion_bounds_remainder() {
        let input = AlternatingSeriesInput {
            magnitudes: (1..10_000).map(|n| 1.0 / n as f64).collect(),
        };
        let result = LeibnizCriterionLambda.apply(&input).unwrap();
        assert!(result.converges_by_leibniz);
        assert!(result.remainder_bound.unwrap() < 0.001);
    }

    #[test]
    fn abel_summation_emits_radial_sums() {
        let input = AlternatingSeriesInput {
            magnitudes: (1..200).map(|n| 1.0 / n as f64).collect(),
        };
        let result = AbelSummationLambda.apply(&input).unwrap();
        assert_eq!(result.abel_sums.len(), 4);
        assert!(result.abel_sums[3].is_finite());
    }

    #[test]
    fn derivative_recovers_quadratic_rates() {
        let input = ScalarSamples1D {
            points: vec![-2.0, -1.0, 0.0, 1.0, 2.0],
            values: vec![4.0, 1.0, 0.0, 1.0, 4.0],
        };
        let result = DerivativeLambda.apply(&input).unwrap();
        assert!((result.first_derivative[2] - 0.0).abs() < 1e-10);
        assert!((result.second_derivative[2] - 2.0).abs() < 1e-10);
    }

    #[test]
    fn gradient_and_hessian_from_axis_jets() {
        let input = ScalarFieldJetInput {
            center: vec![1.0, 2.0],
            step: 0.01,
            center_value: 5.0,
            axis_plus: vec![5.0201, 5.0401],
            axis_minus: vec![4.9801, 4.9601],
        };
        let result = HessianLambda.apply(&input).unwrap();
        assert!((result.gradient[0] - 2.0).abs() < 1e-8);
        assert!((result.gradient[1] - 4.0).abs() < 1e-8);
        assert!((result.hessian_diagonal[0] - 2.0).abs() < 1e-8);
        assert!((result.hessian_diagonal[1] - 2.0).abs() < 1e-8);
    }

    #[test]
    fn jacobian_from_vector_axis_jets() {
        let input = VectorFieldJetInput {
            dimensions: 2,
            step: 0.01,
            axis_plus: vec![vec![1.02, 1.0], vec![1.0, 0.98]],
            axis_minus: vec![vec![0.98, 1.0], vec![1.0, 1.02]],
        };
        let result = JacobianLambda.apply(&input).unwrap();
        assert_eq!(result.rows, 2);
        assert_eq!(result.cols, 2);
        assert!((result.entries[0][0] - 2.0).abs() < 1e-10);
        assert!((result.entries[1][1] + 2.0).abs() < 1e-10);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for DirectComparisonLambda {}
