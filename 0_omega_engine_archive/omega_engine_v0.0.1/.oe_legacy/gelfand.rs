
use std::f64::consts::PI;

pub struct TestFunction<F> {
    pub phi: F,
}

impl<F: Fn(f64) -> f64> TestFunction<F> {
    pub fn new(phi: F) -> Self {
        Self { phi }
    }

    pub fn eval(&self, x: f64) -> f64 {
        (self.phi)(x)
    }
}

pub fn gaussian_test(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    TestFunction::new(move |x: f64| (-alpha * x * x).exp())
}

pub fn gaussian_wavefunction(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    let norm = (alpha / PI).powf(0.25);
    TestFunction::new(move |x: f64| norm * (-alpha * x * x / 2.0).exp())
}

pub enum Distribution {
    Regular {
        bounds: (f64, f64),
        n_quad: usize,
    },

    DiracDelta { center: f64 },

    DiracDerivative { center: f64 },
}

pub fn pairing<F, G>(dist: &Distribution, phi: &TestFunction<F>, f: Option<G>) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    match dist {
        Distribution::DiracDelta { center } => {
            phi.eval(*center)
        }
        Distribution::DiracDerivative { center } => {
            let h = 1e-8;
            let x0 = *center;
            -(phi.eval(x0 + h) - phi.eval(x0 - h)) / (2.0 * h)
        }
        Distribution::Regular { bounds, n_quad } => {
            let f = f.expect("Regular distribution requires an L¹_loc function f");
            let (a, b) = *bounds;
            let n = *n_quad;
            let step = (b - a) / n as f64;
            let integrand = |x: f64| f(x) * phi.eval(x);
            let mut sum = 0.5 * (integrand(a) + integrand(b));
            for i in 1..n {
                let x = a + i as f64 * step;
                sum += integrand(x);
            }
            sum * step
        }
    }
}

pub fn dirac_delta(x0: f64) -> Distribution {
    Distribution::DiracDelta { center: x0 }
}

pub fn dirac_derivative(x0: f64) -> Distribution {
    Distribution::DiracDerivative { center: x0 }
}

pub fn regular_distribution(a: f64, b: f64, n: usize) -> Distribution {
    Distribution::Regular {
        bounds: (a, b),
        n_quad: n,
    }
}

pub fn l1_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).abs() + f(b).abs());
    for i in 1..n {
        sum += f(a + i as f64 * h).abs();
    }
    sum * h
}

pub fn l2_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).powi(2) + f(b).powi(2));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += f(x).powi(2);
    }
    (sum * h).sqrt()
}

pub fn is_rapidly_decreasing<F: Fn(f64) -> f64>(f: &F, test_point: f64, k_max: u32) -> bool {
    let fx = f(test_point).abs();
    if fx < 1e-15 {
        return true;
    }
    for k in 1..=k_max {
        let poly_bound = test_point.abs().powi(-(k as i32));
        if fx > poly_bound {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dirac_delta_sifting() {
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(0.0);
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_at_point() {
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(3.0);
        let expected = (-9.0_f64).exp();
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - expected).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_derivative() {
        let phi = gaussian_test(1.0);
        let delta_prime = dirac_derivative(0.0);
        assert!(pairing::<_, fn(f64) -> f64>(&delta_prime, &phi, None).abs() < 1e-6);
    }

    #[test]
    fn test_regular_distribution() {
        let phi = TestFunction::new(|x: f64| x * x); // φ = x²
        let dist = regular_distribution(0.0, 1.0, 10000);
        let result = pairing(&dist, &phi, Some(|_x: f64| 1.0));
        assert!((result - 1.0 / 3.0).abs() < 1e-4, "got {}", result);
    }

    #[test]
    fn test_gaussian_is_rapidly_decreasing() {
        let phi = |x: f64| (-x * x).exp();
        assert!(is_rapidly_decreasing(&phi, 10.0, 5));
        assert!(is_rapidly_decreasing(&phi, 20.0, 10));
    }

    #[test]
    fn test_polynomial_is_not_rapidly_decreasing() {
        let p = |x: f64| 1.0 / (1.0 + x * x); // 1/(1+x²) — rational, not Schwartz
        assert!(!is_rapidly_decreasing(&p, 100.0, 5));
    }

    #[test]
    fn test_l2_norm_of_gaussian() {
        let phi = |x: f64| (-x * x).exp();
        let norm = l2_norm(&phi, -10.0, 10.0, 10000);
        let expected = (PI / 2.0).powf(0.25);
        assert!((norm - expected).abs() < 1e-3, "got {}", norm);
    }
}
