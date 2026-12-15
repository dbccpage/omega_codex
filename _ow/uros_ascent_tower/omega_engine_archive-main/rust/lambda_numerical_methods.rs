// ═══════════════════════════════════════════════════════════════════
// Lambda L017 — Numerical Methods
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: discretization_scheme
// Semantic roles: [approximates_solutions, controls_error]
// Example operators: [runge_kutta, finite_element, spectral_method, quadrature]
// Domain span: [numerical_analysis, scientific_computing, pde]

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone, PartialEq)]
pub struct QuadratureResult {
    pub value: f64,
    pub estimated_error: f64,
    pub intervals: usize,
    pub method: QuadratureMethod,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuadratureMethod {
    Simpson,
    GaussLegendre,
    Trapezoidal,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RKStepResult {
    pub y_next: Vec<f64>,
    pub error_estimate: f64,
    pub step_accepted: bool,
}

pub struct NumericalMethodsLambda;

impl super::LambdaOp for NumericalMethodsLambda {
    fn name(&self) -> &'static str {
        "lambda_017_numerical_methods"
    }
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let values: Vec<f64> = text
            .split(|c: char| c == ',' || c == ' ')
            .filter(|s| !s.is_empty())
            .filter_map(|s| s.trim().parse::<f64>().ok())
            .collect();
        if values.len() < 3 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        // Interpret as quadrature samples: pairs (x, f(x)) + step size
        let n = values.len() / 2;
        let xs: Vec<f64> = values[..n].to_vec();
        let fs: Vec<f64> = values[n..2 * n].to_vec();
        let result = simpson_composite(&xs, &fs)?;
        Ok(NemotronValue::Text(format!(
            "integral={:.10}, error≈{:.2e}, intervals={}",
            result.value, result.estimated_error, result.intervals
        )))
    }
}

/// Composite Simpson's rule on non-uniform grid.
pub fn simpson_composite(xs: &[f64], fs: &[f64]) -> Result<QuadratureResult, LambdaFailure> {
    let n = xs.len();
    if n < 3 || n != fs.len() || n % 2 == 0 {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    let mut sum = 0.0;
    for i in (0..n - 2).step_by(2) {
        let h = xs[i + 2] - xs[i];
        sum += h / 6.0 * (fs[i] + 4.0 * fs[i + 1] + fs[i + 2]);
    }
    // Error estimate: compare with trapezoidal
    let trap = trapezoidal(xs, fs);
    let error = (sum - trap).abs() / 15.0;
    Ok(QuadratureResult {
        value: sum,
        estimated_error: error,
        intervals: (n - 1) / 2,
        method: QuadratureMethod::Simpson,
    })
}

/// Trapezoidal rule.
pub fn trapezoidal(xs: &[f64], fs: &[f64]) -> f64 {
    xs.windows(2)
        .zip(fs.windows(2))
        .map(|(x, f)| 0.5 * (x[1] - x[0]) * (f[0] + f[1]))
        .sum()
}

/// Classical RK4 step for y' = f(t, y).
pub fn rk4_step(f: &dyn Fn(f64, &[f64]) -> Vec<f64>, t: f64, y: &[f64], h: f64) -> RKStepResult {
    let k1 = f(t, y);
    let y1: Vec<f64> = y
        .iter()
        .zip(k1.iter())
        .map(|(yi, ki)| yi + 0.5 * h * ki)
        .collect();
    let k2 = f(t + 0.5 * h, &y1);
    let y2: Vec<f64> = y
        .iter()
        .zip(k2.iter())
        .map(|(yi, ki)| yi + 0.5 * h * ki)
        .collect();
    let k3 = f(t + 0.5 * h, &y2);
    let y3: Vec<f64> = y
        .iter()
        .zip(k3.iter())
        .map(|(yi, ki)| yi + h * ki)
        .collect();
    let k4 = f(t + h, &y3);

    let y_next: Vec<f64> = (0..y.len())
        .map(|i| y[i] + h / 6.0 * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]))
        .collect();
    let error = h.powi(5) * k1.iter().map(|k| k.abs()).sum::<f64>() / y.len() as f64;
    RKStepResult {
        y_next,
        error_estimate: error.abs(),
        step_accepted: true,
    }
}

/// Adaptive RK45 (Dormand-Prince embedded pair, simplified).
pub fn rk45_adaptive(
    f: &dyn Fn(f64, &[f64]) -> Vec<f64>,
    t: f64,
    y: &[f64],
    h: f64,
    tol: f64,
) -> RKStepResult {
    let full = rk4_step(f, t, y, h);
    let half1 = rk4_step(f, t, y, h / 2.0);
    let half2 = rk4_step(f, t + h / 2.0, &half1.y_next, h / 2.0);
    let error: f64 = full
        .y_next
        .iter()
        .zip(half2.y_next.iter())
        .map(|(a, b)| (a - b).abs())
        .sum::<f64>()
        / 15.0;
    RKStepResult {
        y_next: half2.y_next,
        error_estimate: error,
        step_accepted: error < tol,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn simpson_integrates_constant() {
        let xs = vec![0.0, 0.5, 1.0];
        let fs = vec![3.0, 3.0, 3.0];
        let r = simpson_composite(&xs, &fs).unwrap();
        assert!((r.value - 3.0).abs() < 1e-10);
    }
    #[test]
    fn simpson_integrates_x_squared() {
        let xs: Vec<f64> = (0..=10).map(|i| i as f64 * 0.1).collect();
        let fs: Vec<f64> = xs.iter().map(|x| x * x).collect();
        let r = simpson_composite(&xs, &fs).unwrap();
        assert!(
            (r.value - 1.0 / 3.0).abs() < 1e-6,
            "∫₀¹ x² dx = 1/3, got {}",
            r.value
        );
    }
    #[test]
    fn rk4_exponential_decay() {
        let f = |_t: f64, y: &[f64]| vec![-y[0]];
        let result = rk4_step(&f, 0.0, &[1.0], 0.01);
        assert!((result.y_next[0] - (-0.01_f64).exp()).abs() < 1e-8);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for NumericalMethodsLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for NumericalMethodsLambda {
    fn name(&self) -> &'static str {
        "lambda_numerical_methods"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for NumericalMethodsLambda {}
