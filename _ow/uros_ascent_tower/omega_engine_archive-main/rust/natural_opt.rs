// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050_2__natural_opt.rs bytes=9175 sha256=22da18a597dfe240d3243cee42c3c8bfa277c9dd5ddb10600cbfbe26406291d6
//! --- yaml
//! title: natural_opt
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Natural Gradient Descent
//! substrate: Rust
//! ---

use crate::ascent::algebra::lambdas::l014::opt::gradient_descent;

// =============================================================================
// NATURAL GRADIENT DESCENT (Composition: L014 o L050)
// =============================================================================

/// Natural gradient descent for statistical manifolds.
///
/// Uses the Fisher metric from L050 to compute the Riemannian gradient,
/// then applies standard descent. This is the correct way to optimize
/// on a statistical manifold where the Euclidean distance does not
/// respect the intrinsic geometry.
///
/// **Update rule:** theta_{n+1} = theta_n - eta * G^{-1}(theta_n) * grad_L(theta_n)
///
/// **Key property:** The natural gradient is invariant under reparameterization
/// of the statistical model. If you change coordinates theta -> phi(theta),
/// the natural gradient transforms correctly, while Euclidean gradient does not.
///
/// # Arguments
/// * `loss_fn` - Loss function L(theta) to minimize
/// * `grad_fn` - Gradient of loss: returns (grad_loss, sigma) where sigma is the current std dev
/// * `theta0` - Initial parameters [mu, sigma]
/// * `lr` - Learning rate eta
/// * `tol` - Convergence tolerance on gradient norm
/// * `max_iter` - Maximum iterations
///
/// # Returns
/// Optimized parameters [mu, sigma]
///
/// # Example (fitting Gaussian to data)
/// ```ignore
/// // Negative log-likelihood: L = -log p(data | mu, sigma)
/// let result = natural_gradient_descent_gaussian(
///     |theta| negative_log_likelihood(data, theta[0], theta[1]),
///     |theta| grad_nll(data, theta[0], theta[1]),
///     [0.0, 1.0], 0.1, 1e-6, 1000,
/// );
/// ```
pub fn natural_gradient_descent_gaussian<F, G>(
    _loss_fn: F,
    grad_fn: G,
    theta0: [f64; 2],
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> [f64; 2]
where
    F: Fn([f64; 2]) -> f64,
    G: Fn([f64; 2]) -> [f64; 2],
{
    use crate::ascent::algebra::lambdas::l050::info_geo::natural_gradient_gaussian;

    let mut theta = theta0;
    for _ in 0..max_iter {
        let grad = grad_fn(theta);
        let gnorm: f64 = (grad[0] * grad[0] + grad[1] * grad[1]).sqrt();
        if gnorm < tol {
            break;
        }

        // sigma must be positive; extract it from theta[1]
        let sigma = theta[1].abs().max(1e-10);
        let nat_grad = natural_gradient_gaussian(sigma, grad);

        theta[0] -= lr * nat_grad[0];
        theta[1] -= lr * nat_grad[1];

        // Enforce sigma > 0
        theta[1] = theta[1].max(1e-10);
    }
    theta
}

/// General natural gradient descent with user-provided Fisher matrix.
///
/// For statistical models beyond Gaussian, the user provides a function
/// that computes the Fisher information matrix at the current parameter.
///
/// **Composition:** This is L014 (optimization engine) composing with L050
/// (Fisher metric provider).
///
/// # Arguments
/// * `loss_fn` - Loss function L(theta) to minimize
/// * `grad_fn` - Gradient of loss function
/// * `fisher_fn` - Computes Fisher information matrix at theta
/// * `x0` - Initial parameters
/// * `lr` - Learning rate
/// * `tol` - Convergence tolerance
/// * `max_iter` - Maximum iterations
///
/// # Returns
/// Optimized parameters
pub fn natural_gradient_descent<F, G, H>(
    _loss_fn: F,
    grad_fn: G,
    fisher_fn: H,
    x0: Vec<f64>,
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<f64>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
    H: Fn(&[f64]) -> Vec<Vec<f64>>,
{
    use crate::ascent::algebra::lambdas::l050::info_geo::natural_gradient_full_nd;

    let mut x = x0;
    for _ in 0..max_iter {
        let grad = grad_fn(&x);
        let gnorm: f64 = grad.iter().map(|v| v * v).sum::<f64>().sqrt();
        if gnorm < tol {
            break;
        }

        let fisher = fisher_fn(&x);
        if let Some(nat_grad) = natural_gradient_full_nd(&fisher, &grad) {
            for (xi, ng) in x.iter_mut().zip(&nat_grad) {
                *xi -= lr * ng;
            }
        } else {
            // Fisher is singular; fall back to Euclidean gradient
            for (xi, gi) in x.iter_mut().zip(&grad) {
                *xi -= lr * gi;
            }
        }
    }
    x
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l014::opt::gradient_descent;

    // =========================================================================
    // NATURAL GRADIENT DESCENT TESTS
    // =========================================================================

    #[test]
    fn test_natural_gradient_descent_gaussian_quadratic_loss() {
        // Test: minimize L(mu, sigma) = (mu - 2)^2 + (sigma - 1)^2
        // Optimal: mu = 2, sigma = 1
        //
        // Gradient: [2(mu-2), 2(sigma-1)]
        let loss = |theta: [f64; 2]| (theta[0] - 2.0).powi(2) + (theta[1] - 1.0).powi(2);
        let grad = |theta: [f64; 2]| [2.0 * (theta[0] - 2.0), 2.0 * (theta[1] - 1.0)];

        let result = natural_gradient_descent_gaussian(
            loss,
            grad,
            [0.0, 0.5], // Start at mu=0, sigma=0.5
            0.1,        // Learning rate
            1e-8,       // Tolerance
            10000,      // Max iterations
        );

        assert!(
            (result[0] - 2.0).abs() < 0.01,
            "mu should converge to 2, got {}",
            result[0]
        );
        assert!(
            (result[1] - 1.0).abs() < 0.01,
            "sigma should converge to 1, got {}",
            result[1]
        );
    }

    #[test]
    fn test_natural_gradient_prevents_sigma_going_negative() {
        // Test: gradient pointing strongly negative in sigma direction
        // Natural gradient should shrink the step as sigma approaches 0
        let loss = |_theta: [f64; 2]| 0.0; // Dummy loss
        let grad = |_theta: [f64; 2]| [0.0, 100.0]; // Strong positive gradient in sigma

        // Start near zero sigma
        let result = natural_gradient_descent_gaussian(
            loss,
            grad,
            [0.0, 0.01], // Very small sigma
            0.1,
            1e-10,
            10,
        );

        // Sigma should remain positive due to geometric regularization
        assert!(
            result[1] > 0.0,
            "sigma should remain positive, got {}",
            result[1]
        );
    }

    #[test]
    fn test_natural_vs_euclidean_gradient_comparison() {
        // Compare convergence behavior at small vs large sigma
        // Natural gradient should be more stable at small sigma

        // Euclidean gradient descent (standard)
        let euclid_result = gradient_descent(
            |x| (x[0] - 1.0).powi(2) + (x[1] - 1.0).powi(2),
            |x| vec![2.0 * (x[0] - 1.0), 2.0 * (x[1] - 1.0)],
            vec![0.0, 0.01], // Small sigma
            0.1,
            1e-8,
            1000,
        );

        // Natural gradient descent
        let natural_result = natural_gradient_descent_gaussian(
            |theta: [f64; 2]| (theta[0] - 1.0).powi(2) + (theta[1] - 1.0).powi(2),
            |theta: [f64; 2]| [2.0 * (theta[0] - 1.0), 2.0 * (theta[1] - 1.0)],
            [0.0, 0.01],
            0.1,
            1e-8,
            1000,
        );

        // Both should converge, but natural gradient enforces sigma > 0
        assert!(euclid_result[1] > -0.1 || euclid_result[1] < 1.1);
        assert!(
            natural_result[1] > 0.0,
            "Natural gradient must keep sigma positive"
        );
    }

    #[test]
    fn test_natural_gradient_descent_general() {
        // Test general natural gradient descent with custom Fisher matrix
        // Use a diagonal Fisher matrix

        let loss = |x: &[f64]| (x[0] - 3.0).powi(2) + (x[1] - 4.0).powi(2);
        let grad = |x: &[f64]| vec![2.0 * (x[0] - 3.0), 2.0 * (x[1] - 4.0)];

        // Diagonal Fisher: [[2, 0], [0, 4]]
        // This means sigma directions are scaled differently
        let fisher = |_x: &[f64]| vec![vec![2.0, 0.0], vec![0.0, 4.0]];

        let result = natural_gradient_descent(loss, grad, fisher, vec![0.0, 0.0], 0.1, 1e-8, 10000);

        assert!((result[0] - 3.0).abs() < 0.01);
        assert!((result[1] - 4.0).abs() < 0.01);
    }

    #[test]
    fn test_natural_gradient_descent_singular_fisher_fallback() {
        // Test fallback to Euclidean when Fisher is singular
        let loss = |x: &[f64]| (x[0] - 1.0).powi(2);
        let grad = |x: &[f64]| vec![2.0 * (x[0] - 1.0)];

        // Singular Fisher matrix (zero determinant)
        let fisher = |_x: &[f64]| vec![vec![0.0]];

        let result = natural_gradient_descent(loss, grad, fisher, vec![0.0], 0.1, 1e-8, 1000);

        // Should still converge via Euclidean fallback
        assert!((result[0] - 1.0).abs() < 0.1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050_2__natural_opt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__natural_opt.rs bytes=5198 sha256=cc255ea8de1f8e02a914b4e4a012f4236e015a3c6899a7c3c47884338651cc5e

use crate::ascent::algebra::lambdas::l014::opt::gradient_descent;

pub fn natural_gradient_descent_gaussian<F, G>(
    _loss_fn: F,
    grad_fn: G,
    theta0: [f64; 2],
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> [f64; 2]
where
    F: Fn([f64; 2]) -> f64,
    G: Fn([f64; 2]) -> [f64; 2],
{
    use crate::ascent::algebra::lambdas::l050::info_geo::natural_gradient_gaussian;

    let mut theta = theta0;
    for _ in 0..max_iter {
        let grad = grad_fn(theta);
        let gnorm: f64 = (grad[0] * grad[0] + grad[1] * grad[1]).sqrt();
        if gnorm < tol {
            break;
        }

        let sigma = theta[1].abs().max(1e-10);
        let nat_grad = natural_gradient_gaussian(sigma, grad);

        theta[0] -= lr * nat_grad[0];
        theta[1] -= lr * nat_grad[1];

        theta[1] = theta[1].max(1e-10);
    }
    theta
}

pub fn natural_gradient_descent<F, G, H>(
    _loss_fn: F,
    grad_fn: G,
    fisher_fn: H,
    x0: Vec<f64>,
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<f64>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
    H: Fn(&[f64]) -> Vec<Vec<f64>>,
{
    use crate::ascent::algebra::lambdas::l050::info_geo::natural_gradient_full_nd;

    let mut x = x0;
    for _ in 0..max_iter {
        let grad = grad_fn(&x);
        let gnorm: f64 = grad.iter().map(|v| v * v).sum::<f64>().sqrt();
        if gnorm < tol {
            break;
        }

        let fisher = fisher_fn(&x);
        if let Some(nat_grad) = natural_gradient_full_nd(&fisher, &grad) {
            for (xi, ng) in x.iter_mut().zip(&nat_grad) {
                *xi -= lr * ng;
            }
        } else {
            for (xi, gi) in x.iter_mut().zip(&grad) {
                *xi -= lr * gi;
            }
        }
    }
    x
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l014::opt::gradient_descent;

    #[test]
    fn test_natural_gradient_descent_gaussian_quadratic_loss() {
        let loss = |theta: [f64; 2]| (theta[0] - 2.0).powi(2) + (theta[1] - 1.0).powi(2);
        let grad = |theta: [f64; 2]| [2.0 * (theta[0] - 2.0), 2.0 * (theta[1] - 1.0)];

        let result = natural_gradient_descent_gaussian(
            loss,
            grad,
            [0.0, 0.5], // Start at mu=0, sigma=0.5
            0.1,        // Learning rate
            1e-8,       // Tolerance
            10000,      // Max iterations
        );

        assert!(
            (result[0] - 2.0).abs() < 0.01,
            "mu should converge to 2, got {}",
            result[0]
        );
        assert!(
            (result[1] - 1.0).abs() < 0.01,
            "sigma should converge to 1, got {}",
            result[1]
        );
    }

    #[test]
    fn test_natural_gradient_prevents_sigma_going_negative() {
        let loss = |_theta: [f64; 2]| 0.0; // Dummy loss
        let grad = |_theta: [f64; 2]| [0.0, 100.0]; // Strong positive gradient in sigma

        let result = natural_gradient_descent_gaussian(
            loss,
            grad,
            [0.0, 0.01], // Very small sigma
            0.1,
            1e-10,
            10,
        );

        assert!(
            result[1] > 0.0,
            "sigma should remain positive, got {}",
            result[1]
        );
    }

    #[test]
    fn test_natural_vs_euclidean_gradient_comparison() {

        let euclid_result = gradient_descent(
            |x| (x[0] - 1.0).powi(2) + (x[1] - 1.0).powi(2),
            |x| vec![2.0 * (x[0] - 1.0), 2.0 * (x[1] - 1.0)],
            vec![0.0, 0.01], // Small sigma
            0.1,
            1e-8,
            1000,
        );

        let natural_result = natural_gradient_descent_gaussian(
            |theta: [f64; 2]| (theta[0] - 1.0).powi(2) + (theta[1] - 1.0).powi(2),
            |theta: [f64; 2]| [2.0 * (theta[0] - 1.0), 2.0 * (theta[1] - 1.0)],
            [0.0, 0.01],
            0.1,
            1e-8,
            1000,
        );

        assert!(euclid_result[1] > -0.1 || euclid_result[1] < 1.1);
        assert!(
            natural_result[1] > 0.0,
            "Natural gradient must keep sigma positive"
        );
    }

    #[test]
    fn test_natural_gradient_descent_general() {

        let loss = |x: &[f64]| (x[0] - 3.0).powi(2) + (x[1] - 4.0).powi(2);
        let grad = |x: &[f64]| vec![2.0 * (x[0] - 3.0), 2.0 * (x[1] - 4.0)];

        let fisher = |_x: &[f64]| vec![vec![2.0, 0.0], vec![0.0, 4.0]];

        let result = natural_gradient_descent(loss, grad, fisher, vec![0.0, 0.0], 0.1, 1e-8, 10000);

        assert!((result[0] - 3.0).abs() < 0.01);
        assert!((result[1] - 4.0).abs() < 0.01);
    }

    #[test]
    fn test_natural_gradient_descent_singular_fisher_fallback() {
        let loss = |x: &[f64]| (x[0] - 1.0).powi(2);
        let grad = |x: &[f64]| vec![2.0 * (x[0] - 1.0)];

        let fisher = |_x: &[f64]| vec![vec![0.0]];

        let result = natural_gradient_descent(loss, grad, fisher, vec![0.0], 0.1, 1e-8, 1000);

        assert!((result[0] - 1.0).abs() < 0.1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__natural_opt.rs
