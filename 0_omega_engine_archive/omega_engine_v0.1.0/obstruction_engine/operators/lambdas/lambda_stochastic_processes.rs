// ═══════════════════════════════════════════════════════════════════
// Lambda L018 — Stochastic Processes
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: stochastic_kernel
// Semantic roles: [models_random_evolution, computes_transition_laws, propagates_distributions]
// Example operators: [markov_kernel, martingale_check, ito_step, fokker_planck_operator]
// Domain span: [probability, stochastic_processes, dynamical_systems]

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// Markov transition kernel (row-stochastic matrix).
#[derive(Debug, Clone, PartialEq)]
pub struct MarkovKernel {
    pub states: usize,
    pub transition: Vec<Vec<f64>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MartingaleCheckResult {
    pub is_martingale: bool,
    pub max_deviation: f64,
    pub conditional_means: Vec<f64>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ItoStepResult {
    pub x_next: f64,
    pub drift_contribution: f64,
    pub diffusion_contribution: f64,
}

pub struct StochasticProcessesLambda;

impl super::LambdaOp for StochasticProcessesLambda {
    fn name(&self) -> &'static str {
        "lambda_018_stochastic_processes"
    }
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let values: Vec<f64> = text
            .split(|c: char| c == ',' || c == ' ')
            .filter(|s| !s.is_empty())
            .filter_map(|s| s.trim().parse::<f64>().ok())
            .collect();
        if values.len() < 4 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        // Interpret as a 2x2 transition matrix
        let kernel = construct_markov_kernel(&[values[..2].to_vec(), values[2..4].to_vec()])?;
        let stationary = stationary_distribution(&kernel)?;
        Ok(NemotronValue::Text(format!(
            "states={}, stationary=[{}]",
            kernel.states,
            stationary
                .iter()
                .map(|v| format!("{:.6}", v))
                .collect::<Vec<_>>()
                .join(",")
        )))
    }
}

/// Construct and validate a Markov kernel from a row-stochastic matrix.
pub fn construct_markov_kernel(rows: &[Vec<f64>]) -> Result<MarkovKernel, LambdaFailure> {
    let n = rows.len();
    if n == 0 {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    for row in rows {
        if row.len() != n {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        if row.iter().any(|x| *x < -1e-10 || !x.is_finite()) {
            return Err(LambdaFailure::OutsideAdmissibleDomain);
        }
        let sum: f64 = row.iter().sum();
        if (sum - 1.0).abs() > 1e-6 {
            return Err(LambdaFailure::OutsideAdmissibleDomain);
        }
    }
    Ok(MarkovKernel {
        states: n,
        transition: rows.to_vec(),
    })
}

/// Compute stationary distribution π such that πP = π via power iteration.
pub fn stationary_distribution(kernel: &MarkovKernel) -> Result<Vec<f64>, LambdaFailure> {
    let n = kernel.states;
    let mut pi = vec![1.0 / n as f64; n];
    for _ in 0..1000 {
        let mut next = vec![0.0; n];
        for j in 0..n {
            for i in 0..n {
                next[j] += pi[i] * kernel.transition[i][j];
            }
        }
        let diff: f64 = pi.iter().zip(next.iter()).map(|(a, b)| (a - b).abs()).sum();
        pi = next;
        if diff < 1e-12 {
            break;
        }
    }
    Ok(pi)
}

/// Martingale check: verify E[X_{n+1} | F_n] ≈ X_n.
pub fn martingale_check(values: &[f64], tolerance: f64) -> MartingaleCheckResult {
    if values.len() < 3 {
        return MartingaleCheckResult {
            is_martingale: false,
            max_deviation: f64::INFINITY,
            conditional_means: vec![],
        };
    }
    let mut max_dev = 0.0_f64;
    let mut cond_means = Vec::with_capacity(values.len() - 1);
    for i in 0..values.len() - 1 {
        let mean = values[i]; // Under martingale property, E[X_{n+1}|X_n] = X_n
        let dev = (values[i + 1] - mean).abs();
        max_dev = max_dev.max(dev);
        cond_means.push(mean);
    }
    // Check if increments have zero mean
    let increments: Vec<f64> = values.windows(2).map(|w| w[1] - w[0]).collect();
    let mean_incr: f64 = increments.iter().sum::<f64>() / increments.len() as f64;
    MartingaleCheckResult {
        is_martingale: mean_incr.abs() < tolerance,
        max_deviation: max_dev,
        conditional_means: cond_means,
    }
}

/// Euler-Maruyama step for SDE: dX = μ(X)dt + σ(X)dW.
pub fn euler_maruyama_step(x: f64, mu: f64, sigma: f64, dt: f64, dw: f64) -> ItoStepResult {
    let drift = mu * dt;
    let diffusion = sigma * dw;
    ItoStepResult {
        x_next: x + drift + diffusion,
        drift_contribution: drift,
        diffusion_contribution: diffusion,
    }
}

/// Fokker-Planck operator: ∂ₜp = -∂ₓ(μp) + ½∂²ₓ(σ²p).
/// Discrete approximation on uniform grid.
pub fn fokker_planck_step(p: &[f64], mu: &[f64], sigma: &[f64], dx: f64, dt: f64) -> Vec<f64> {
    let n = p.len();
    let mut p_next = p.to_vec();
    for i in 1..n - 1 {
        let drift = -(mu[i + 1] * p[i + 1] - mu[i - 1] * p[i - 1]) / (2.0 * dx);
        let diffusion = (sigma[i + 1].powi(2) * p[i + 1] - 2.0 * sigma[i].powi(2) * p[i]
            + sigma[i - 1].powi(2) * p[i - 1])
            / (2.0 * dx * dx);
        p_next[i] = p[i] + dt * (drift + diffusion);
    }
    // Normalize to preserve total probability
    let total: f64 = p_next.iter().sum();
    if total > 1e-300 {
        for v in &mut p_next {
            *v /= total;
        }
    }
    p_next
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn doubly_stochastic_uniform_stationary() {
        let k = construct_markov_kernel(&[vec![0.5, 0.5], vec![0.5, 0.5]]).unwrap();
        let pi = stationary_distribution(&k).unwrap();
        assert!((pi[0] - 0.5).abs() < 1e-6);
        assert!((pi[1] - 0.5).abs() < 1e-6);
    }
    #[test]
    fn absorbing_chain_stationary() {
        let k = construct_markov_kernel(&[vec![1.0, 0.0], vec![0.3, 0.7]]).unwrap();
        let pi = stationary_distribution(&k).unwrap();
        assert!(
            (pi[0] - 1.0).abs() < 1e-4,
            "Absorbing state should have π=1"
        );
    }
    #[test]
    fn euler_maruyama_pure_drift() {
        let r = euler_maruyama_step(1.0, 2.0, 0.0, 0.1, 0.5);
        assert!((r.x_next - 1.2).abs() < 1e-10);
        assert!(r.diffusion_contribution.abs() < 1e-15);
    }
    #[test]
    fn constant_sequence_is_martingale() {
        let vals = vec![5.0, 5.0, 5.0, 5.0, 5.0];
        let r = martingale_check(&vals, 0.01);
        assert!(r.is_martingale);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for StochasticProcessesLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for StochasticProcessesLambda {
    fn name(&self) -> &'static str {
        "lambda_stochastic_processes"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for StochasticProcessesLambda {}
