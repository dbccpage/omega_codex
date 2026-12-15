// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_1__normal.rs bytes=2386 sha256=b198c9edaf752f0ccbb1a5cf2a6ac7f59435b532c96a1a11198b33178de88ab3
//! # L018_1 — Normal Distribution
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Continuous Probability Space
//! substrate: Rust
//!
//! Extracted from L018 to maintain primitive purity.
//! Continuous Gaussian distributions logic.
//!
//! Tower bridges:
//!   down → l016_1 (error function)

/// Normal distribution: pdf N(x; μ, σ²) = exp(-(x-μ)²/2σ²) / (σ√2π).
pub fn normal_pdf(x: f64, mu: f64, sigma: f64) -> f64 {
    let z = (x - mu) / sigma;
    (-0.5 * z * z).exp() / (sigma * (2.0 * std::f64::consts::PI).sqrt())
}

/// Normal CDF via error function: Φ(x) = ½(1 + erf(x/√2)).
pub fn normal_cdf(x: f64, mu: f64, sigma: f64) -> f64 {
    use crate::ascent::lambdas::l016_1::erf::erf;
    0.5 * (1.0 + erf((x - mu) / (sigma * std::f64::consts::SQRT_2)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pdf_peak_at_mean() {
        // N(μ; μ, σ) = 1/(σ√2π) — the peak value
        let sigma = 1.0;
        let expected = 1.0 / (sigma * (2.0 * std::f64::consts::PI).sqrt());
        let val = normal_pdf(0.0, 0.0, sigma);
        assert!((val - expected).abs() < 1e-12);
    }

    #[test]
    fn test_pdf_symmetry() {
        // N(μ+d; μ, σ) = N(μ-d; μ, σ)
        let mu = 3.0;
        let sigma = 2.0;
        let d = 1.5;
        let left = normal_pdf(mu - d, mu, sigma);
        let right = normal_pdf(mu + d, mu, sigma);
        assert!((left - right).abs() < 1e-14);
    }

    #[test]
    fn test_cdf_at_mean_is_half() {
        // Φ(μ) = 0.5
        let val = normal_cdf(0.0, 0.0, 1.0);
        assert!((val - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_cdf_monotone() {
        // CDF is monotonically increasing
        let a = normal_cdf(-1.0, 0.0, 1.0);
        let b = normal_cdf(0.0, 0.0, 1.0);
        let c = normal_cdf(1.0, 0.0, 1.0);
        assert!(a < b);
        assert!(b < c);
    }

    #[test]
    fn test_cdf_known_values() {
        // Standard normal: Φ(1) ≈ 0.8413, Φ(-1) ≈ 0.1587
        let phi_1 = normal_cdf(1.0, 0.0, 1.0);
        let phi_neg1 = normal_cdf(-1.0, 0.0, 1.0);
        assert!((phi_1 - 0.8413).abs() < 1e-3);
        assert!((phi_neg1 - 0.1587).abs() < 1e-3);
        // Symmetry: Φ(x) + Φ(-x) = 1
        assert!((phi_1 + phi_neg1 - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_1__normal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__normal.rs bytes=1632 sha256=a14760378a200c08f6d15ceee16c547e6cd7fa9fb9378cfd07a20e28c9b1d90c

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__normal.rs
