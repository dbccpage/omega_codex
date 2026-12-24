
use std::f64::consts::PI;

pub fn gamma(z: f64) -> f64 {
    if z < 0.5 {
        PI / ((PI * z).sin() * gamma(1.0 - z))
    } else {
        let g = 7.0;
        let c = [
            0.99999999999980993,
            676.5203681218851,
            -1259.1392167224028,
            771.32342877765313,
            -176.61502916214059,
            12.507343278686905,
            -0.13857109526572012,
            9.9843695780195716e-6,
            1.5056327351493116e-7,
        ];
        let mut x = c[0];
        let z = z - 1.0;
        for (i, &ci) in c[1..].iter().enumerate() {
            x += ci / (z + i as f64 + 1.0);
        }
        let t = z + g + 0.5;
        (2.0 * PI).sqrt() * t.powf(z + 0.5) * (-t).exp() * x
    }
}

pub fn beta(a: f64, b: f64) -> f64 {
    gamma(a) * gamma(b) / gamma(a + b)
}

pub use crate::ascent::algebra::lambdas::l016_1::erf::{erf, erfc};

pub use crate::ascent::algebra::lambdas::l016_2::legendre::legendre;

pub fn digamma(mut x: f64) -> f64 {
    let mut result = 0.0;
    while x < 6.0 {
        result -= 1.0 / x;
        x += 1.0;
    }
    result + x.ln() - 1.0 / (2.0 * x) - 1.0 / (12.0 * x * x) + 1.0 / (120.0 * x.powi(4))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        assert!((gamma(1.0) - 1.0).abs() < 1e-8); // 0! = 1
        assert!((gamma(5.0) - 24.0).abs() < 1e-6); // 4! = 24
        assert!((gamma(0.5) - PI.sqrt()).abs() < 1e-8); // Γ(1/2) = √π
    }

    #[test]
    fn test_erf_bounds() {
        assert!(erf(0.0).abs() < 1e-10);
        assert!((erf(10.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_legendre_orthogonality_check() {
        assert!((legendre(0, 0.0) - 1.0).abs() < 1e-10);
        assert!(legendre(1, 0.0).abs() < 1e-10);
        assert!((legendre(2, 0.0) + 0.5).abs() < 1e-10);
    }
}
