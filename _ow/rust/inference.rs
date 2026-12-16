// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__inference.rs bytes=4987 sha256=6572c41838c4daaf59a2068891cfc71c041c1ea12b57ebb3a1595cda5f480534
//! # L017_1 — Statistical Inference (MLE)
//!
//! Maximum Likelihood Estimation: given a parametric model f(x|θ)
//! and observed data {xᵢ}, find θ̂ = argmax L(θ).
//!
//! The MLE operator composes:
//!   - L010 (summation): Σ ln f(xᵢ|θ) — log-likelihood
//!   - L005 (differentiation): dℓ/dθ — score function
//!   - L007 / L017 (root/optimize): solve dℓ/dθ = 0
//!
//! Tower bridges:
//!   down → l010 (sum), l005 (diff), l016 (probability density)
//!          l006_2 (gamma: sampling distributions of estimators)
//!   up   → Bayesian inference, Fisher information, Cramér-Rao bound

/// Log-likelihood: ℓ(θ) = Σ ln f(xᵢ|θ).
///
/// `log_density` computes ln f(x|θ) for given x and θ.
pub fn log_likelihood<F>(data: &[f64], theta: f64, log_density: F) -> f64
where
    F: Fn(f64, f64) -> f64, // (x, θ) → ln f(x|θ)
{
    data.iter().map(|&x| log_density(x, theta)).sum()
}

/// Score function: S(θ) = dℓ/dθ (via numerical differentiation).
pub fn score<F>(data: &[f64], theta: f64, log_density: F) -> f64
where
    F: Fn(f64, f64) -> f64,
{
    let h = 1e-7 * theta.abs().max(1e-7);
    let ll_plus = log_likelihood(data, theta + h, &log_density);
    let ll_minus = log_likelihood(data, theta - h, &log_density);
    (ll_plus - ll_minus) / (2.0 * h)
}

/// Maximum Likelihood Estimator via Newton-Raphson on the score function.
///
/// Finds θ̂ such that S(θ̂) = dℓ/dθ = 0 with S'(θ̂) < 0 (maximum).
pub fn mle_newton<F>(
    data: &[f64],
    theta0: f64,
    log_density: F,
    tol: f64,
    max_iter: u32,
) -> Option<f64>
where
    F: Fn(f64, f64) -> f64,
{
    let mut theta = theta0;
    for _ in 0..max_iter {
        let s = score(data, theta, &log_density);
        // Numerical second derivative for Newton step
        let h = 1e-5 * theta.abs().max(1e-5);
        let s_plus = score(data, theta + h, &log_density);
        let s_minus = score(data, theta - h, &log_density);
        let s_prime = (s_plus - s_minus) / (2.0 * h);
        if s_prime.abs() < 1e-15 {
            return None;
        }
        let delta = s / s_prime;
        theta -= delta;
        if theta <= 0.0 {
            theta = 1e-10;
        } // positivity constraint
        if delta.abs() < tol {
            return Some(theta);
        }
    }
    Some(theta)
}

/// MLE for exponential distribution: θ̂ = n/Σxᵢ (closed-form).
///
/// This is the analytic MLE that doesn't need Newton-Raphson.
pub fn mle_exponential(data: &[f64]) -> f64 {
    let n = data.len() as f64;
    let sum: f64 = data.iter().sum();
    n / sum
}

/// Bias of the exponential MLE: E[θ̂] = nθ/(n-1).
/// Returns the bias factor (multiply by true θ to get E[θ̂]).
pub fn exponential_mle_bias_factor(n: usize) -> f64 {
    let n = n as f64;
    n / (n - 1.0)
}

/// Variance of the exponential MLE: Var(θ̂) = n²θ²/[(n-1)²(n-2)].
/// Returns the coefficient (multiply by θ² to get Var(θ̂)).
pub fn exponential_mle_variance_coeff(n: usize) -> f64 {
    let n = n as f64;
    (n * n) / ((n - 1.0) * (n - 1.0) * (n - 2.0))
}

/// Fisher information for exponential: I(θ) = n/θ².
/// The Cramér-Rao lower bound on variance is 1/I(θ) = θ²/n.
pub fn fisher_info_exponential(n: usize, theta: f64) -> f64 {
    n as f64 / (theta * theta)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: [f64; 5] = [1.2, 0.7, 0.4, 1.5, 0.9];

    #[test]
    fn test_mle_exponential_closed_form() {
        let theta_hat = mle_exponential(&DATA);
        // θ̂ = 5/4.7 ≈ 1.06383
        assert!((theta_hat - 5.0 / 4.7).abs() < 1e-10);
    }

    #[test]
    fn test_mle_newton_matches_closed_form() {
        // Exponential log-density: ln f(x|θ) = ln(θ) - θx
        let log_density = |x: f64, theta: f64| theta.ln() - theta * x;
        let theta_hat = mle_newton(&DATA, 0.5, log_density, 1e-10, 100).unwrap();
        let closed_form = mle_exponential(&DATA);
        assert!(
            (theta_hat - closed_form).abs() < 1e-5,
            "Newton: {}, closed: {}",
            theta_hat,
            closed_form
        );
    }

    #[test]
    fn test_log_likelihood() {
        let log_density = |x: f64, theta: f64| theta.ln() - theta * x;
        let theta = 1.0;
        let ll = log_likelihood(&DATA, theta, log_density);
        // ℓ(1) = 5·ln(1) − 1·4.7 = 0 − 4.7 = -4.7
        assert!((ll - (-4.7)).abs() < 1e-10);
    }

    #[test]
    fn test_bias_factor() {
        // n=5: E[θ̂] = 5θ/4 = 1.25θ
        let bias = exponential_mle_bias_factor(5);
        assert!((bias - 5.0 / 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_variance_coeff() {
        // n=5: Var(θ̂)/θ² = 25/(16·3) = 25/48 ≈ 0.52083
        let var_coeff = exponential_mle_variance_coeff(5);
        assert!((var_coeff - 25.0 / 48.0).abs() < 1e-10, "got {}", var_coeff);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__inference.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__inference.rs bytes=3168 sha256=7ddecca6231b2f42e9463ba2745d147ee8ef81caee0e1ddbd58a56f49dfb2968

pub fn log_likelihood<F>(data: &[f64], theta: f64, log_density: F) -> f64
where
    F: Fn(f64, f64) -> f64, // (x, θ) → ln f(x|θ)
{
    data.iter().map(|&x| log_density(x, theta)).sum()
}

pub fn score<F>(data: &[f64], theta: f64, log_density: F) -> f64
where
    F: Fn(f64, f64) -> f64,
{
    let h = 1e-7 * theta.abs().max(1e-7);
    let ll_plus = log_likelihood(data, theta + h, &log_density);
    let ll_minus = log_likelihood(data, theta - h, &log_density);
    (ll_plus - ll_minus) / (2.0 * h)
}

pub fn mle_newton<F>(
    data: &[f64],
    theta0: f64,
    log_density: F,
    tol: f64,
    max_iter: u32,
) -> Option<f64>
where
    F: Fn(f64, f64) -> f64,
{
    let mut theta = theta0;
    for _ in 0..max_iter {
        let s = score(data, theta, &log_density);
        let h = 1e-5 * theta.abs().max(1e-5);
        let s_plus = score(data, theta + h, &log_density);
        let s_minus = score(data, theta - h, &log_density);
        let s_prime = (s_plus - s_minus) / (2.0 * h);
        if s_prime.abs() < 1e-15 {
            return None;
        }
        let delta = s / s_prime;
        theta -= delta;
        if theta <= 0.0 {
            theta = 1e-10;
        } // positivity constraint
        if delta.abs() < tol {
            return Some(theta);
        }
    }
    Some(theta)
}

pub fn mle_exponential(data: &[f64]) -> f64 {
    let n = data.len() as f64;
    let sum: f64 = data.iter().sum();
    n / sum
}

pub fn exponential_mle_bias_factor(n: usize) -> f64 {
    let n = n as f64;
    n / (n - 1.0)
}

pub fn exponential_mle_variance_coeff(n: usize) -> f64 {
    let n = n as f64;
    (n * n) / ((n - 1.0) * (n - 1.0) * (n - 2.0))
}

pub fn fisher_info_exponential(n: usize, theta: f64) -> f64 {
    n as f64 / (theta * theta)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATA: [f64; 5] = [1.2, 0.7, 0.4, 1.5, 0.9];

    #[test]
    fn test_mle_exponential_closed_form() {
        let theta_hat = mle_exponential(&DATA);
        assert!((theta_hat - 5.0 / 4.7).abs() < 1e-10);
    }

    #[test]
    fn test_mle_newton_matches_closed_form() {
        let log_density = |x: f64, theta: f64| theta.ln() - theta * x;
        let theta_hat = mle_newton(&DATA, 0.5, log_density, 1e-10, 100).unwrap();
        let closed_form = mle_exponential(&DATA);
        assert!(
            (theta_hat - closed_form).abs() < 1e-5,
            "Newton: {}, closed: {}",
            theta_hat,
            closed_form
        );
    }

    #[test]
    fn test_log_likelihood() {
        let log_density = |x: f64, theta: f64| theta.ln() - theta * x;
        let theta = 1.0;
        let ll = log_likelihood(&DATA, theta, log_density);
        assert!((ll - (-4.7)).abs() < 1e-10);
    }

    #[test]
    fn test_bias_factor() {
        let bias = exponential_mle_bias_factor(5);
        assert!((bias - 5.0 / 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_variance_coeff() {
        let var_coeff = exponential_mle_variance_coeff(5);
        assert!((var_coeff - 25.0 / 48.0).abs() < 1e-10, "got {}", var_coeff);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__inference.rs
