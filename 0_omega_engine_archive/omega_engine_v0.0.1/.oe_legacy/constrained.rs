
pub fn lagrange_residual(grad_f: &[f64], grad_g: &[f64], lambda: f64) -> f64 {
    grad_f
        .iter()
        .zip(grad_g)
        .map(|(df, dg)| (df - lambda * dg).powi(2))
        .sum::<f64>()
        .sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_stationarity_zero_residual() {
        let grad_f = vec![2.0, 4.0, 6.0];
        let grad_g = vec![1.0, 2.0, 3.0];
        let lambda = 2.0;
        let r = lagrange_residual(&grad_f, &grad_g, lambda);
        assert!(r.abs() < 1e-15);
    }

    #[test]
    fn test_nonzero_residual() {
        let grad_f = vec![3.0, 4.0];
        let grad_g = vec![1.0, 0.0];
        let r = lagrange_residual(&grad_f, &grad_g, 3.0);
        assert!((r - 4.0).abs() < 1e-12);
    }

    #[test]
    fn test_residual_nonnegative() {
        let grad_f = vec![1.0, -2.0, 3.0];
        let grad_g = vec![0.5, -1.0, 1.5];
        let r = lagrange_residual(&grad_f, &grad_g, 0.0);
        assert!(r >= 0.0);
    }

    #[test]
    fn test_circle_constraint_optimum() {
        let s = 1.0 / 2.0_f64.sqrt();
        let grad_f = vec![1.0, 1.0];
        let grad_g = vec![2.0 * s, 2.0 * s];
        let lambda = s;
        let r = lagrange_residual(&grad_f, &grad_g, lambda);
        assert!(r < 1e-12);
    }
}
