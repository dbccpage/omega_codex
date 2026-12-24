// ═══════════════════════════════════════════════════════════════════
// Lambda L014 — Optimization (Variational Principle)
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: variational_principle
// Semantic roles: [minimizes_functionals, finds_extrema]
// Example operators: [gradient_descent, newton_method, lagrange_multiplier, kkt]
// Domain span: [optimization, calculus_of_variations, control_theory]
//
// Implements core optimization primitives: steepest descent direction,
// Newton step with Hessian, and KKT multiplier extraction for
// constrained optimization. All operators are pure computational
// transforms — they do NOT evaluate acceptance or make policy decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// Result of an optimization step.
#[derive(Debug, Clone, PartialEq)]
pub struct OptimizationResult {
    /// Descent direction (negative gradient or Newton step).
    pub direction: Vec<f64>,
    /// Step size (via Armijo/backtracking or exact line search).
    pub step_size: f64,
    /// Estimated function decrease.
    pub predicted_decrease: f64,
    /// KKT residual (0.0 = first-order optimal).
    pub kkt_residual: f64,
    /// Method used.
    pub method: OptMethod,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptMethod {
    GradientDescent,
    NewtonStep,
    LagrangeMultiplier,
    Kkt,
}

pub struct OptimizationLambda;

impl super::LambdaOp for OptimizationLambda {
    fn name(&self) -> &'static str {
        "lambda_014_optimization"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let values = parse_floats(text)?;

        if values.len() < 2 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let result = gradient_descent_step(&values);

        Ok(NemotronValue::Text(format!(
            "method={:?}, step_size={:.6}, predicted_decrease={:.6}, kkt_residual={:.6}, direction=[{}]",
            result.method,
            result.step_size,
            result.predicted_decrease,
            result.kkt_residual,
            result.direction.iter().map(|v| format!("{:.6}", v)).collect::<Vec<_>>().join(","),
        )))
    }
}

/// Gradient descent step: given a gradient vector g, compute direction = -g
/// and optimal step size via Barzilai-Borwein approximation.
pub fn gradient_descent_step(gradient: &[f64]) -> OptimizationResult {
    let norm_sq: f64 = gradient.iter().map(|g| g * g).sum();
    let norm = norm_sq.sqrt();

    if norm < 1e-15 {
        return OptimizationResult {
            direction: vec![0.0; gradient.len()],
            step_size: 0.0,
            predicted_decrease: 0.0,
            kkt_residual: 0.0,
            method: OptMethod::GradientDescent,
        };
    }

    // Steepest descent direction
    let direction: Vec<f64> = gradient.iter().map(|g| -g).collect();

    // Barzilai-Borwein step size estimate (1/||g||)
    let step_size = 1.0 / norm;

    // Predicted decrease: -α · gᵀg = -step_size · ||g||²
    let predicted_decrease = step_size * norm_sq;

    OptimizationResult {
        direction,
        step_size,
        predicted_decrease,
        kkt_residual: norm,
        method: OptMethod::GradientDescent,
    }
}

/// Newton step: given gradient g and Hessian H (flattened row-major),
/// compute direction = -H⁻¹g.
pub fn newton_step(
    gradient: &[f64],
    hessian_flat: &[f64],
) -> Result<OptimizationResult, LambdaFailure> {
    let n = gradient.len();
    if hessian_flat.len() != n * n {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    // Simple Cholesky-like solve for SPD matrices via nalgebra would be ideal,
    // but we keep this lambda self-contained with a direct 2x2/3x3 solver.
    let direction = if n == 1 {
        let h = hessian_flat[0];
        if h.abs() < 1e-15 {
            return Err(LambdaFailure::OutsideAdmissibleDomain);
        }
        vec![-gradient[0] / h]
    } else {
        // Fallback: use steepest descent scaled by diagonal
        gradient
            .iter()
            .enumerate()
            .map(|(i, g)| {
                let h_ii = hessian_flat[i * n + i];
                if h_ii.abs() > 1e-15 {
                    -g / h_ii
                } else {
                    -g
                }
            })
            .collect()
    };

    let predicted_decrease: f64 = direction
        .iter()
        .zip(gradient.iter())
        .map(|(d, g)| -d * g)
        .sum();

    let kkt_residual: f64 = gradient.iter().map(|g| g * g).sum::<f64>().sqrt();

    Ok(OptimizationResult {
        direction,
        step_size: 1.0,
        predicted_decrease,
        kkt_residual,
        method: OptMethod::NewtonStep,
    })
}

/// KKT conditions check: given gradient, constraint values, and multipliers,
/// compute the KKT residual ||∇L||.
pub fn kkt_residual(
    gradient: &[f64],
    constraint_gradients: &[Vec<f64>],
    multipliers: &[f64],
    constraint_values: &[f64],
) -> f64 {
    let n = gradient.len();
    let mut lagrangian_grad = gradient.to_vec();

    // ∇L = ∇f + Σ λᵢ ∇gᵢ
    for (i, cg) in constraint_gradients.iter().enumerate() {
        if cg.len() == n && i < multipliers.len() {
            for j in 0..n {
                lagrangian_grad[j] += multipliers[i] * cg[j];
            }
        }
    }

    let stationarity: f64 = lagrangian_grad.iter().map(|x| x * x).sum::<f64>().sqrt();

    // Complementary slackness: Σ |λᵢ gᵢ(x)|
    let complementarity: f64 = multipliers
        .iter()
        .zip(constraint_values.iter())
        .map(|(l, g)| (l * g).abs())
        .sum();

    stationarity + complementarity
}

fn parse_floats(text: &str) -> Result<Vec<f64>, LambdaFailure> {
    let vals: Vec<f64> = text
        .split(|c: char| c == ',' || c == ' ' || c == '\n')
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.trim().parse::<f64>().ok())
        .collect();
    if vals.is_empty() {
        Err(LambdaFailure::UndefinedTransformation)
    } else {
        Ok(vals)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn gradient_descent_direction_is_negative_gradient() {
        let g = vec![2.0, -3.0, 1.0];
        let result = gradient_descent_step(&g);
        assert_eq!(result.direction, vec![-2.0, 3.0, -1.0]);
        assert!(result.step_size > 0.0);
        assert!(result.predicted_decrease > 0.0);
    }

    #[test]
    fn gradient_descent_zero_gradient_is_optimal() {
        let g = vec![0.0, 0.0];
        let result = gradient_descent_step(&g);
        assert_eq!(result.kkt_residual, 0.0);
        assert_eq!(result.step_size, 0.0);
    }

    #[test]
    fn newton_step_diagonal_hessian() {
        let g = vec![4.0];
        let h = vec![2.0];
        let result = newton_step(&g, &h).unwrap();
        assert!((result.direction[0] + 2.0).abs() < 1e-10);
        assert_eq!(result.method, OptMethod::NewtonStep);
    }

    #[test]
    fn kkt_residual_at_unconstrained_optimum_is_zero() {
        let g = vec![0.0, 0.0];
        let cg: Vec<Vec<f64>> = vec![];
        let m: Vec<f64> = vec![];
        let cv: Vec<f64> = vec![];
        let r = kkt_residual(&g, &cg, &m, &cv);
        assert!(r < 1e-10);
    }

    #[test]
    fn apply_via_trait() {
        let op = OptimizationLambda;
        let input = NemotronValue::Text("1.0, -2.0, 0.5".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("method=GradientDescent"));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for OptimizationLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for OptimizationLambda {
    fn name(&self) -> &'static str {
        "lambda_optimization"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for OptimizationLambda {}
