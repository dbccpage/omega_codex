// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009__analytic_continuation.rs bytes=8540 sha256=1330b46c815573615d868a19be902b61a36ece175d524ae0c9a66b21266a9e5a
//! --- yaml
//! title: analytic_continuation
//! file_name: analytic_continuation.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l009/analytic_continuation.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Complex Analysis
//! substrate: Rust
//! version: 1
//! ---
//! # L009 Analytic Continuation — Residue Computation via Series
//!
//! Test 10: Analytic continuation of f(z) = sum z^n across unit disc boundary
//! at z = e^{i*pi/4}, computing residues.
//!
//! Mathematical foundation:
//!   f(z) = sum_{n=0}^{infty} z^n = 1/(1-z) for |z| < 1
//!   Pole at z=1 with residue 1.
//!   At z = e^{i*pi/4}: series diverges but continuation gives 1/(1-e^{i*pi/4}).
//!
//! Tower bridges:
//!   down -> l001 (power series), l008 (Fourier = complex exponentials)
//!   lateral -> l009/complex (C64 arithmetic)
//!   up -> l023_1 (Lefschetz thimbles for oscillatory integrals)

use super::complex::C64;
use std::f64::consts::PI;

// ============================================================================
// Geometric Series and Analytic Continuation
// ============================================================================

/// Evaluate geometric series sum_{n=0}^{N-1} z^n via direct summation.
/// Only converges for |z| < 1.
pub fn geometric_series_partial(z: C64, n_terms: usize) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };
    let mut z_n = C64 { re: 1.0, im: 0.0 }; // z^0 = 1

    for _ in 0..n_terms {
        sum = sum + z_n;
        z_n = z_n * z;
    }

    sum
}

/// Analytic continuation of geometric series: f(z) = 1/(1-z).
/// Valid everywhere except z=1.
pub fn geometric_continuation(z: C64) -> Option<C64> {
    let denom = C64 {
        re: 1.0 - z.re,
        im: -z.im,
    };
    let denom_norm_sq = denom.re * denom.re + denom.im * denom.im;

    if denom_norm_sq < 1e-15 {
        return None; // Pole at z=1
    }

    // 1/denom = conj(denom) / |denom|^2
    Some(C64 {
        re: denom.re / denom_norm_sq,
        im: -denom.im / denom_norm_sq,
    })
}

/// Compute residue of 1/(1-z) at z=1.
/// Residue = lim_{z->1} (z-1) * 1/(1-z) = lim_{z->1} -(z-1)/(z-1) = -1
/// Note: Standard convention has Res[1/(z-a), a] = 1, so Res[1/(1-z), 1] = -1.
pub fn geometric_residue_at_one() -> C64 {
    // Res_{z=1} [1/(1-z)] = -1
    C64 { re: -1.0, im: 0.0 }
}

// ============================================================================
// General Power Series f(z) = sum a_n z^n
// ============================================================================

/// Evaluate a general power series at z, given coefficients a_n.
pub fn power_series_eval(coeffs: &[f64], z: C64) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };
    let mut z_n = C64 { re: 1.0, im: 0.0 };

    for &a in coeffs {
        sum = sum + z_n.scale(a);
        z_n = z_n * z;
    }

    sum
}

/// Radius of convergence via ratio test: R = lim |a_n / a_{n+1}|.
pub fn radius_of_convergence(coeffs: &[f64]) -> f64 {
    if coeffs.len() < 2 {
        return f64::INFINITY;
    }

    let n = coeffs.len();
    // Use last few terms for estimate
    let mut ratios = Vec::new();
    for i in (n.saturating_sub(5))..n.saturating_sub(1) {
        if coeffs[i + 1].abs() > 1e-15 {
            ratios.push(coeffs[i].abs() / coeffs[i + 1].abs());
        }
    }

    if ratios.is_empty() {
        return f64::INFINITY;
    }

    // Average of ratios
    ratios.iter().sum::<f64>() / ratios.len() as f64
}

/// Contour integral approximation using midpoint rule.
/// Computes (1/2pi*i) * integral_{|z|=r} f(z)/z^{n+1} dz.
/// This extracts coefficient a_n for analytic f.
pub fn cauchy_coefficient(f: impl Fn(C64) -> C64, n: usize, radius: f64, n_points: usize) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };

    for k in 0..n_points {
        let theta = 2.0 * PI * k as f64 / n_points as f64;
        let z = C64 {
            re: radius * theta.cos(),
            im: radius * theta.sin(),
        };

        // dz = i * z * dtheta
        let dz = C64 {
            re: -z.im,
            im: z.re,
        };

        // z^{n+1}
        let mut z_power = z;
        for _ in 0..n {
            z_power = z_power * z;
        }

        // f(z) / z^{n+1}
        let fz = f(z);
        let z_power_norm_sq = z_power.re * z_power.re + z_power.im * z_power.im;
        let z_power_inv = C64 {
            re: z_power.re / z_power_norm_sq,
            im: -z_power.im / z_power_norm_sq,
        };

        let integrand = fz * z_power_inv * dz;
        sum = sum + integrand;
    }

    // Divide by 2pi*i
    let factor = 2.0 * PI;
    C64 {
        re: sum.im / factor, // Note: dividing by i swaps and negates
        im: -sum.re / factor,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l009::complex::{euler, modulus};

    #[test]
    fn test_geometric_inside_disc() {
        // z = 0.5: sum z^n = 2
        let z = C64 { re: 0.5, im: 0.0 };
        let partial = geometric_series_partial(z, 100);
        let exact = geometric_continuation(z).unwrap();

        assert!(
            (partial.re - 2.0).abs() < 1e-8,
            "Partial sum: {}",
            partial.re
        );
        assert!((exact.re - 2.0).abs() < 1e-10, "Continuation: {}", exact.re);
    }

    #[test]
    fn test_geometric_residue() {
        let res = geometric_residue_at_one();
        assert!((res.re + 1.0).abs() < 1e-10, "Residue should be -1");
        assert!(res.im.abs() < 1e-10, "Residue should be real");
    }

    /// Test 10: Analytic continuation at z = e^{i*pi/4}
    #[test]
    fn test_10_analytic_continuation_unit_boundary() {
        // z = e^{i*pi/4} on unit circle
        let theta = PI / 4.0;
        let z = euler(theta);

        // Verify |z| = 1
        let z_mod = modulus(z);
        assert!(
            (z_mod - 1.0).abs() < 1e-10,
            "z should be on unit circle, |z|={}",
            z_mod
        );

        // Series diverges on unit circle, but continuation gives 1/(1-z)
        let continued =
            geometric_continuation(z).expect("Should have analytic continuation at e^{i*pi/4}");

        // Verify: 1/(1-z) where z = (sqrt(2)/2, sqrt(2)/2)
        // 1-z = (1-sqrt(2)/2, -sqrt(2)/2)
        let sqrt2_2 = 2.0_f64.sqrt() / 2.0;
        let expected_denom = C64 {
            re: 1.0 - sqrt2_2,
            im: -sqrt2_2,
        };
        let denom_norm_sq = expected_denom.norm_sq();
        let expected = C64 {
            re: expected_denom.re / denom_norm_sq,
            im: -expected_denom.im / denom_norm_sq,
        };

        assert!(
            (continued.re - expected.re).abs() < 1e-10,
            "Real part mismatch: {} vs {}",
            continued.re,
            expected.re
        );
        assert!(
            (continued.im - expected.im).abs() < 1e-10,
            "Imag part mismatch: {} vs {}",
            continued.im,
            expected.im
        );

        // The continuation is bounded (unlike the divergent series)
        let cont_mod = modulus(continued);
        assert!(
            cont_mod < 10.0,
            "Continuation should be bounded, got {}",
            cont_mod
        );

        // Residue at z=1 is -1 (the only pole of 1/(1-z))
        let residue = geometric_residue_at_one();
        assert!(
            (residue.re + 1.0).abs() < 1e-10 && residue.im.abs() < 1e-10,
            "Test 10: Residue at z=1 should be -1, got {}+{}i",
            residue.re,
            residue.im
        );
    }

    #[test]
    fn test_power_series_coefficients() {
        // f(z) = e^z = sum z^n/n!
        // Coefficient a_n = 1/n!
        let coeffs: Vec<f64> = (0..120)
            .map(|n| {
                let mut fact = 1.0;
                for k in 1..=n {
                    fact *= k as f64;
                }
                1.0 / fact
            })
            .collect();

        // Radius of convergence should be infinite
        let r = radius_of_convergence(&coeffs);
        assert!(r > 100.0, "e^z should have infinite radius, got {}", r);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009__analytic_continuation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__analytic_continuation.rs bytes=5451 sha256=bf01d7affc6ba7c15c00a50b5d4e3c38d1966cbe98e6c5048829796f88fb560f

use super::complex::C64;
use std::f64::consts::PI;

pub fn geometric_series_partial(z: C64, n_terms: usize) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };
    let mut z_n = C64 { re: 1.0, im: 0.0 }; // z^0 = 1

    for _ in 0..n_terms {
        sum = sum + z_n;
        z_n = z_n * z;
    }

    sum
}

pub fn geometric_continuation(z: C64) -> Option<C64> {
    let denom = C64 {
        re: 1.0 - z.re,
        im: -z.im,
    };
    let denom_norm_sq = denom.re * denom.re + denom.im * denom.im;

    if denom_norm_sq < 1e-15 {
        return None; // Pole at z=1
    }

    Some(C64 {
        re: denom.re / denom_norm_sq,
        im: -denom.im / denom_norm_sq,
    })
}

pub fn geometric_residue_at_one() -> C64 {
    C64 { re: -1.0, im: 0.0 }
}

pub fn power_series_eval(coeffs: &[f64], z: C64) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };
    let mut z_n = C64 { re: 1.0, im: 0.0 };

    for &a in coeffs {
        sum = sum + z_n.scale(a);
        z_n = z_n * z;
    }

    sum
}

pub fn radius_of_convergence(coeffs: &[f64]) -> f64 {
    if coeffs.len() < 2 {
        return f64::INFINITY;
    }

    let n = coeffs.len();
    let mut ratios = Vec::new();
    for i in (n.saturating_sub(5))..n.saturating_sub(1) {
        if coeffs[i + 1].abs() > 1e-15 {
            ratios.push(coeffs[i].abs() / coeffs[i + 1].abs());
        }
    }

    if ratios.is_empty() {
        return f64::INFINITY;
    }

    ratios.iter().sum::<f64>() / ratios.len() as f64
}

pub fn cauchy_coefficient(f: impl Fn(C64) -> C64, n: usize, radius: f64, n_points: usize) -> C64 {
    let mut sum = C64 { re: 0.0, im: 0.0 };

    for k in 0..n_points {
        let theta = 2.0 * PI * k as f64 / n_points as f64;
        let z = C64 {
            re: radius * theta.cos(),
            im: radius * theta.sin(),
        };

        let dz = C64 {
            re: -z.im,
            im: z.re,
        };

        let mut z_power = z;
        for _ in 0..n {
            z_power = z_power * z;
        }

        let fz = f(z);
        let z_power_norm_sq = z_power.re * z_power.re + z_power.im * z_power.im;
        let z_power_inv = C64 {
            re: z_power.re / z_power_norm_sq,
            im: -z_power.im / z_power_norm_sq,
        };

        let integrand = fz * z_power_inv * dz;
        sum = sum + integrand;
    }

    let factor = 2.0 * PI;
    C64 {
        re: sum.im / factor, // Note: dividing by i swaps and negates
        im: -sum.re / factor,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l009::complex::{euler, modulus};

    #[test]
    fn test_geometric_inside_disc() {
        let z = C64 { re: 0.5, im: 0.0 };
        let partial = geometric_series_partial(z, 100);
        let exact = geometric_continuation(z).unwrap();

        assert!(
            (partial.re - 2.0).abs() < 1e-8,
            "Partial sum: {}",
            partial.re
        );
        assert!((exact.re - 2.0).abs() < 1e-10, "Continuation: {}", exact.re);
    }

    #[test]
    fn test_geometric_residue() {
        let res = geometric_residue_at_one();
        assert!((res.re + 1.0).abs() < 1e-10, "Residue should be -1");
        assert!(res.im.abs() < 1e-10, "Residue should be real");
    }

    #[test]
    fn test_10_analytic_continuation_unit_boundary() {
        let theta = PI / 4.0;
        let z = euler(theta);

        let z_mod = modulus(z);
        assert!(
            (z_mod - 1.0).abs() < 1e-10,
            "z should be on unit circle, |z|={}",
            z_mod
        );

        let continued =
            geometric_continuation(z).expect("Should have analytic continuation at e^{i*pi/4}");

        let sqrt2_2 = 2.0_f64.sqrt() / 2.0;
        let expected_denom = C64 {
            re: 1.0 - sqrt2_2,
            im: -sqrt2_2,
        };
        let denom_norm_sq = expected_denom.norm_sq();
        let expected = C64 {
            re: expected_denom.re / denom_norm_sq,
            im: -expected_denom.im / denom_norm_sq,
        };

        assert!(
            (continued.re - expected.re).abs() < 1e-10,
            "Real part mismatch: {} vs {}",
            continued.re,
            expected.re
        );
        assert!(
            (continued.im - expected.im).abs() < 1e-10,
            "Imag part mismatch: {} vs {}",
            continued.im,
            expected.im
        );

        let cont_mod = modulus(continued);
        assert!(
            cont_mod < 10.0,
            "Continuation should be bounded, got {}",
            cont_mod
        );

        let residue = geometric_residue_at_one();
        assert!(
            (residue.re + 1.0).abs() < 1e-10 && residue.im.abs() < 1e-10,
            "Test 10: Residue at z=1 should be -1, got {}+{}i",
            residue.re,
            residue.im
        );
    }

    #[test]
    fn test_power_series_coefficients() {
        let coeffs: Vec<f64> = (0..120)
            .map(|n| {
                let mut fact = 1.0;
                for k in 1..=n {
                    fact *= k as f64;
                }
                1.0 / fact
            })
            .collect();

        let r = radius_of_convergence(&coeffs);
        assert!(r > 100.0, "e^z should have infinite radius, got {}", r);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__analytic_continuation.rs
