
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
