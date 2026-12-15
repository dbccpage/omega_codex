
pub fn poly_derivative(coeffs: &[f64]) -> Vec<f64> {
    coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &c)| i as f64 * c)
        .collect()
}

pub fn poly_antiderivative(coeffs: &[f64]) -> Vec<f64> {
    let mut result = vec![0.0]; // constant term = 0
    for (i, &c) in coeffs.iter().enumerate() {
        result.push(c / (i + 1) as f64);
    }
    result
}

pub fn poly_deriv_n_at(coeffs: &[f64], x: f64, n: usize) -> f64 {
    let mut c: Vec<f64> = coeffs.to_vec();
    for _ in 0..n {
        c = poly_derivative(&c);
        if c.is_empty() {
            return 0.0;
        }
    }
    c.iter().rev().fold(0.0, |acc, &ci| acc * x + ci)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poly_derivative_quadratic() {
        let deriv = poly_derivative(&[1.0, 3.0, 1.0]);
        assert_eq!(deriv, vec![3.0, 2.0]);
    }

    #[test]
    fn test_poly_derivative_constant() {
        let deriv = poly_derivative(&[5.0]);
        assert!(deriv.is_empty());
    }

    #[test]
    fn test_poly_antiderivative() {
        let anti = poly_antiderivative(&[1.0, 2.0]);
        assert!((anti[0] - 0.0).abs() < 1e-10);
        assert!((anti[1] - 1.0).abs() < 1e-10);
        assert!((anti[2] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_poly_deriv_then_anti_roundtrip() {
        let orig = vec![1.0, 3.0, 1.0]; // 1 + 3x + x²
        let anti = poly_antiderivative(&poly_derivative(&orig));
        assert!((anti[1] - orig[1]).abs() < 1e-10);
        assert!((anti[2] - orig[2]).abs() < 1e-10);
    }

    #[test]
    fn test_deriv_n_at() {
        let deriv2 = poly_deriv_n_at(&[0.0, 0.0, 0.0, 1.0], 2.0, 2);
        assert!((deriv2 - 12.0).abs() < 1e-10);
    }
}
