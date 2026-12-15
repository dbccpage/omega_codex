
pub fn normal_pdf(x: f64, mu: f64, sigma: f64) -> f64 {
    let z = (x - mu) / sigma;
    (-0.5 * z * z).exp() / (sigma * (2.0 * std::f64::consts::PI).sqrt())
}

pub fn normal_cdf(x: f64, mu: f64, sigma: f64) -> f64 {
    use crate::ascent::lambdas::l016_1::erf::erf;
    0.5 * (1.0 + erf((x - mu) / (sigma * std::f64::consts::SQRT_2)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pdf_peak_at_mean() {
        let sigma = 1.0;
        let expected = 1.0 / (sigma * (2.0 * std::f64::consts::PI).sqrt());
        let val = normal_pdf(0.0, 0.0, sigma);
        assert!((val - expected).abs() < 1e-12);
    }

    #[test]
    fn test_pdf_symmetry() {
        let mu = 3.0;
        let sigma = 2.0;
        let d = 1.5;
        let left = normal_pdf(mu - d, mu, sigma);
        let right = normal_pdf(mu + d, mu, sigma);
        assert!((left - right).abs() < 1e-14);
    }

    #[test]
    fn test_cdf_at_mean_is_half() {
        let val = normal_cdf(0.0, 0.0, 1.0);
        assert!((val - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_cdf_monotone() {
        let a = normal_cdf(-1.0, 0.0, 1.0);
        let b = normal_cdf(0.0, 0.0, 1.0);
        let c = normal_cdf(1.0, 0.0, 1.0);
        assert!(a < b);
        assert!(b < c);
    }

    #[test]
    fn test_cdf_known_values() {
        let phi_1 = normal_cdf(1.0, 0.0, 1.0);
        let phi_neg1 = normal_cdf(-1.0, 0.0, 1.0);
        assert!((phi_1 - 0.8413).abs() < 1e-3);
        assert!((phi_neg1 - 0.1587).abs() < 1e-3);
        assert!((phi_1 + phi_neg1 - 1.0).abs() < 1e-10);
    }
}
