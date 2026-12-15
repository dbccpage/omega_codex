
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
