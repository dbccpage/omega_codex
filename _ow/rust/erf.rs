// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__erf.rs bytes=1944 sha256=701ae27c6612f47a4a3db6c4ae5fff2720c3a9c0eaca947833c6968c43bac100
//! # L016_1 — Error Function
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Special Functions (Gaussian Integrals)
//! substrate: Rust
//!
//! Extracted from L016 to maintain primitive purity.
//! Core analytic function arising from integrating the Gaussian distribution.
//!
//! Tower bridges:
//!   up   → l018 (normal distribution CDF)

/// Error function erf(x) = (2/√π) ∫₀ˣ e^{-t²} dt. Via series for small x.
pub fn erf(x: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    // Horner's method approximation (max error 1.5e-7)
    let t = 1.0 / (1.0 + 0.3275911 * x.abs());
    let poly = t
        * (0.254829592
            + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))));
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    sign * (1.0 - poly * (-x * x).exp())
}

/// Complementary error function: erfc(x) = 1 - erf(x).
pub fn erfc(x: f64) -> f64 {
    1.0 - erf(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_erf_at_zero() {
        assert!((erf(0.0)).abs() < 1e-10);
    }

    #[test]
    fn test_erf_large_positive_approaches_one() {
        assert!((erf(5.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_erf_antisymmetry() {
        // erf(-x) = -erf(x)
        for x in [0.5_f64, 1.0, 2.0] {
            assert!((erf(-x) + erf(x)).abs() < 1e-10, "antisymmetry at {}", x);
        }
    }

    #[test]
    fn test_erfc_complement_identity() {
        // erf(x) + erfc(x) = 1
        for x in [-1.0_f64, 0.0, 0.7, 2.5] {
            assert!(
                (erf(x) + erfc(x) - 1.0).abs() < 1e-10,
                "complement at {}",
                x
            );
        }
    }

    #[test]
    fn test_erf_known_value() {
        // erf(1) ≈ 0.8427007929 (Abramowitz & Stegun)
        assert!((erf(1.0) - 0.8427007929).abs() < 1e-5);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__erf.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__erf.rs bytes=1252 sha256=4136596d2ea5efffe026701e6b0a7e5a96baeb2377287716884d7ad8076f54b0

pub fn erf(x: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    let t = 1.0 / (1.0 + 0.3275911 * x.abs());
    let poly = t
        * (0.254829592
            + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))));
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    sign * (1.0 - poly * (-x * x).exp())
}

pub fn erfc(x: f64) -> f64 {
    1.0 - erf(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_erf_at_zero() {
        assert!((erf(0.0)).abs() < 1e-10);
    }

    #[test]
    fn test_erf_large_positive_approaches_one() {
        assert!((erf(5.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_erf_antisymmetry() {
        for x in [0.5_f64, 1.0, 2.0] {
            assert!((erf(-x) + erf(x)).abs() < 1e-10, "antisymmetry at {}", x);
        }
    }

    #[test]
    fn test_erfc_complement_identity() {
        for x in [-1.0_f64, 0.0, 0.7, 2.5] {
            assert!(
                (erf(x) + erfc(x) - 1.0).abs() < 1e-10,
                "complement at {}",
                x
            );
        }
    }

    #[test]
    fn test_erf_known_value() {
        assert!((erf(1.0) - 0.8427007929).abs() < 1e-5);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__erf.rs
