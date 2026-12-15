// ═══════════════════════════════════════════════════════════════════
// Lambda L019 — Numerical Error Analysis
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: error_control_scheme
// Semantic roles: [bounds_roundoff, estimates_truncation, stabilizes_discretization]
// Example operators: [condition_number, local_truncation_error, adaptive_step_control, stability_region]
// Domain span: [numerical_analysis, scientific_computing, approximation_theory]

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone, PartialEq)]
pub struct ErrorAnalysisResult {
    pub condition_number: f64,
    pub estimated_truncation_error: f64,
    pub roundoff_bound: f64,
    pub stable: bool,
}

pub struct NumericalErrorLambda;

impl super::LambdaOp for NumericalErrorLambda {
    fn name(&self) -> &'static str {
        "lambda_019_numerical_error"
    }
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let values: Vec<f64> = text
            .split(|c: char| c == ',' || c == ' ')
            .filter(|s| !s.is_empty())
            .filter_map(|s| s.trim().parse::<f64>().ok())
            .collect();
        if values.len() < 2 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        // Interpret as (value, perturbation) pairs for condition estimation
        let result = backward_error_analysis(&values[0], &values[1..]);
        Ok(NemotronValue::Text(format!(
            "condition={:.6}, truncation={:.2e}, roundoff={:.2e}, stable={}",
            result.condition_number,
            result.estimated_truncation_error,
            result.roundoff_bound,
            result.stable,
        )))
    }
}

/// Condition number estimate: κ ≈ |x · f'(x) / f(x)|.
/// Given f(x) and f(x+δ), estimates κ via finite difference.
pub fn condition_number_estimate(f_x: f64, f_x_perturbed: f64, x: f64, delta: f64) -> f64 {
    if f_x.abs() < 1e-300 || delta.abs() < 1e-300 {
        return f64::INFINITY;
    }
    let df_dx = (f_x_perturbed - f_x) / delta;
    (x * df_dx / f_x).abs()
}

/// Local truncation error from Richardson extrapolation.
/// Given approximations A(h) and A(h/2) of order p, estimates error.
pub fn richardson_error(a_h: f64, a_h2: f64, order: u32) -> f64 {
    let r = 2.0_f64.powi(order as i32);
    (a_h2 - a_h).abs() / (r - 1.0)
}

/// Backward error analysis for a computation.
pub fn backward_error_analysis(nominal: &f64, perturbations: &[f64]) -> ErrorAnalysisResult {
    let max_pert = perturbations
        .iter()
        .map(|p| p.abs())
        .fold(0.0_f64, f64::max);
    let cond = if nominal.abs() > 1e-300 {
        max_pert / nominal.abs() * perturbations.len() as f64
    } else {
        f64::INFINITY
    };
    let roundoff = f64::EPSILON * nominal.abs() * cond;
    ErrorAnalysisResult {
        condition_number: cond,
        estimated_truncation_error: max_pert,
        roundoff_bound: roundoff,
        stable: cond < 1e6,
    }
}

/// Stability region check for Runge-Kutta methods.
/// Returns true if z = h·λ is inside the RK4 stability region.
pub fn rk4_stability_check(h_lambda_re: f64, h_lambda_im: f64) -> bool {
    // RK4 stability function: R(z) = 1 + z + z²/2 + z³/6 + z⁴/24
    let (x, y) = (h_lambda_re, h_lambda_im);
    let z2r = x * x - y * y;
    let z2i = 2.0 * x * y;
    let z3r = z2r * x - z2i * y;
    let z3i = z2r * y + z2i * x;
    let z4r = z3r * x - z3i * y;
    let z4i = z3r * y + z3i * x;
    let rr = 1.0 + x + z2r / 2.0 + z3r / 6.0 + z4r / 24.0;
    let ri = y + z2i / 2.0 + z3i / 6.0 + z4i / 24.0;
    rr * rr + ri * ri <= 1.0
}

/// Adaptive step size controller (PI controller).
pub fn adaptive_step(h_old: f64, error: f64, tolerance: f64, order: u32) -> f64 {
    if error < 1e-300 {
        return h_old * 2.0;
    }
    let safety = 0.9;
    let factor = safety * (tolerance / error).powf(1.0 / (order as f64 + 1.0));
    h_old * factor.clamp(0.2, 5.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn condition_well_conditioned() {
        let kappa = condition_number_estimate(1.0, 1.01, 1.0, 0.01);
        assert!(
            kappa < 2.0,
            "Identity-like function should have κ ≈ 1, got {}",
            kappa
        );
    }
    #[test]
    fn richardson_halving() {
        let err = richardson_error(1.0, 1.001, 2);
        assert!((err - 0.001 / 3.0).abs() < 1e-10);
    }
    #[test]
    fn rk4_origin_stable() {
        assert!(rk4_stability_check(0.0, 0.0));
    }
    #[test]
    fn rk4_large_positive_unstable() {
        assert!(!rk4_stability_check(3.0, 0.0));
    }
    #[test]
    fn rk4_negative_real_stable() {
        assert!(rk4_stability_check(-2.0, 0.0));
    }
    #[test]
    fn adaptive_step_decreases_on_large_error() {
        let h = adaptive_step(1.0, 10.0, 1.0, 4);
        assert!(h < 1.0, "Should decrease step on error > tol");
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for NumericalErrorLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for NumericalErrorLambda {
    fn name(&self) -> &'static str {
        "lambda_numerical_error"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for NumericalErrorLambda {}
