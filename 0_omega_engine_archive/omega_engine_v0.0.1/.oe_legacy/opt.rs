
pub fn gradient_descent<F, G>(
    f: F,
    grad: G,
    x0: Vec<f64>,
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<f64>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
{
    let _ = f; // objective not needed in loop, only grad
    let mut x = x0;
    for _ in 0..max_iter {
        let g = grad(&x);
        let gnorm: f64 = g.iter().map(|v| v * v).sum::<f64>().sqrt();
        if gnorm < tol {
            break;
        }
        for (xi, gi) in x.iter_mut().zip(&g) {
            *xi -= lr * gi;
        }
    }
    x
}

pub fn adam(
    grad_fn: impl Fn(&[f64]) -> Vec<f64>,
    x0: Vec<f64>,
    lr: f64,
    beta1: f64,
    beta2: f64,
    eps: f64,
    max_iter: u32,
) -> Vec<f64> {
    let n = x0.len();
    let mut x = x0;
    let mut m = vec![0.0; n];
    let mut v = vec![0.0; n];
    for t in 1..=max_iter {
        let g = grad_fn(&x);
        for i in 0..n {
            m[i] = beta1 * m[i] + (1.0 - beta1) * g[i];
            v[i] = beta2 * v[i] + (1.0 - beta2) * g[i] * g[i];
            let m_hat = m[i] / (1.0 - beta1.powi(t as i32));
            let v_hat = v[i] / (1.0 - beta2.powi(t as i32));
            x[i] -= lr * m_hat / (v_hat.sqrt() + eps);
        }
    }
    x
}

pub use crate::ascent::algebra::lambdas::l014_1::scalar_opt::golden_section;

pub use crate::ascent::algebra::lambdas::l014_2::constrained::lagrange_residual;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_x2() {
        let min = golden_section(|x| x * x, -1.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6);
    }

    #[test]
    fn test_gradient_descent_quadratic() {
        let result = gradient_descent(
            |x| (x[0] - 3.0).powi(2),
            |x| vec![2.0 * (x[0] - 3.0)],
            vec![0.0],
            0.1,
            1e-8,
            1000,
        );
        assert!((result[0] - 3.0).abs() < 1e-4);
    }
}
