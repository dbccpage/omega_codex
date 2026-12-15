
pub fn inner_product_real<F, G>(phi: F, psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (phi(a) * psi(a) + phi(b) * psi(b));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += phi(x) * psi(x);
    }
    sum * h
}

pub fn expectation_real<F, G>(psi: F, op_psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    inner_product_real(psi, op_psi, a, b, n)
}

pub fn norm_squared<F: Fn(f64) -> f64>(psi: F, a: f64, b: f64, n: usize) -> f64 {
    inner_product_real(&psi, &psi, a, b, n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gaussian_normalization() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let norm2 = norm_squared(psi, -10.0, 10.0, 10000);
        assert!((norm2 - 1.0).abs() < 1e-6, "norm² = {}", norm2);
    }

    #[test]
    fn test_expectation_x_symmetric() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x_psi = move |x: f64| x * psi(x); // x̂ψ
        let expect_x = inner_product_real(psi, x_psi, -10.0, 10.0, 10000);
        assert!(expect_x.abs() < 1e-10, "⟨x⟩ = {}", expect_x);
    }

    #[test]
    fn test_expectation_x2() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x2_psi = move |x: f64| x * x * psi(x); // x̂²ψ
        let expect_x2 = inner_product_real(psi, x2_psi, -10.0, 10.0, 10000);
        assert!((expect_x2 - 0.25).abs() < 1e-4, "⟨x²⟩ = {}", expect_x2);
    }
}
