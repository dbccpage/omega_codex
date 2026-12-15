
pub fn gamma(s: f64) -> f64 {
    const G: f64 = 7.0;
    const C: [f64; 9] = [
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

    if s < 0.5 {
        std::f64::consts::PI / ((std::f64::consts::PI * s).sin() * gamma(1.0 - s))
    } else {
        let s = s - 1.0;
        let mut x = C[0];
        for (i, &c) in C[1..].iter().enumerate() {
            x += c / (s + i as f64 + 1.0);
        }
        let t = s + G + 0.5;
        (2.0 * std::f64::consts::PI).sqrt() * t.powf(s + 0.5) * (-t).exp() * x
    }
}

pub fn ln_gamma(s: f64) -> f64 {
    gamma(s).ln()
}

pub fn factorial(n: u32) -> f64 {
    gamma(n as f64 + 1.0)
}

pub fn gamma_integral(n: u32, alpha: f64) -> f64 {
    factorial(n) / alpha.powf(n as f64 + 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        assert!((gamma(1.0) - 1.0).abs() < 1e-10);
        assert!((gamma(4.0) - 6.0).abs() < 1e-8);
        assert!((gamma(5.0) - 24.0).abs() < 1e-7);
    }

    #[test]
    fn test_gamma_half() {
        assert!((gamma(0.5) - std::f64::consts::PI.sqrt()).abs() < 1e-10);
    }

    #[test]
    fn test_hydrogen_radial_integral() {
        let result = gamma_integral(3, 2.0);
        assert!((result - 0.375).abs() < 1e-10);
    }

    #[test]
    fn test_factorial_via_gamma() {
        assert!((factorial(0) - 1.0).abs() < 1e-10);
        assert!((factorial(5) - 120.0).abs() < 1e-7);
        assert!((factorial(10) - 3628800.0).abs() < 1.0);
    }
}
