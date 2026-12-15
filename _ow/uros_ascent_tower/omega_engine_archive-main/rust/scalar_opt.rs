// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_1__scalar_opt.rs bytes=1956 sha256=d8e0de97fb2f0bea159d0980b049252ea06cc370d06c3ffd9f407b26af7f3c0e
//! # L014_1 — Scalar Optimization
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Derivative-Free Minimization
//! substrate: Rust
//!
//! Extracted from L014 to maintain primitive purity.
//! Operations concerning 1D scalar minimization without gradients.
//!
//! Tower bridges:
//!   down → l003 (scalar comparisons)

/// Golden section search: minimize f on [a, b] without derivatives. O(log n).
pub fn golden_section<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> f64 {
    let phi = (5.0_f64.sqrt() - 1.0) / 2.0; // golden ratio conjugate
    let mut c = b - phi * (b - a);
    let mut d = a + phi * (b - a);
    while (b - a) > tol {
        if f(c) < f(d) {
            b = d;
        } else {
            a = c;
        }
        c = b - phi * (b - a);
        d = a + phi * (b - a);
    }
    (a + b) / 2.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_section_parabola_at_origin() {
        let min = golden_section(|x| x * x, -2.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6, "Expected ~0, got {}", min);
    }

    #[test]
    fn test_golden_section_offset_parabola() {
        let min = golden_section(|x| (x - 3.0).powi(2), 1.0, 5.0, 1e-8);
        assert!((min - 3.0).abs() < 1e-6, "Expected ~3.0, got {}", min);
    }

    #[test]
    fn test_golden_section_respects_tolerance() {
        let tol = 1e-4;
        let min = golden_section(|x| (x - 0.5).powi(2), 0.0, 1.0, tol);
        assert!((min - 0.5).abs() < tol);
    }

    #[test]
    fn test_golden_section_result_in_bracket() {
        // result must always stay inside [a, b]
        let (a, b) = (1.0_f64, 4.0_f64);
        let min = golden_section(|x| (x - 2.5).powi(2), a, b, 1e-6);
        assert!(
            min >= a && min <= b,
            "Result {} outside [{}, {}]",
            min,
            a,
            b
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_1__scalar_opt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__scalar_opt.rs bytes=1475 sha256=9047b13a1afc9e79a09a5a030fcf0bcaf2f97da2ebaaf0c1cf8bcecb82bd0be1

pub fn golden_section<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> f64 {
    let phi = (5.0_f64.sqrt() - 1.0) / 2.0; // golden ratio conjugate
    let mut c = b - phi * (b - a);
    let mut d = a + phi * (b - a);
    while (b - a) > tol {
        if f(c) < f(d) {
            b = d;
        } else {
            a = c;
        }
        c = b - phi * (b - a);
        d = a + phi * (b - a);
    }
    (a + b) / 2.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_section_parabola_at_origin() {
        let min = golden_section(|x| x * x, -2.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6, "Expected ~0, got {}", min);
    }

    #[test]
    fn test_golden_section_offset_parabola() {
        let min = golden_section(|x| (x - 3.0).powi(2), 1.0, 5.0, 1e-8);
        assert!((min - 3.0).abs() < 1e-6, "Expected ~3.0, got {}", min);
    }

    #[test]
    fn test_golden_section_respects_tolerance() {
        let tol = 1e-4;
        let min = golden_section(|x| (x - 0.5).powi(2), 0.0, 1.0, tol);
        assert!((min - 0.5).abs() < tol);
    }

    #[test]
    fn test_golden_section_result_in_bracket() {
        let (a, b) = (1.0_f64, 4.0_f64);
        let min = golden_section(|x| (x - 2.5).powi(2), a, b, 1e-6);
        assert!(
            min >= a && min <= b,
            "Result {} outside [{}, {}]",
            min,
            a,
            b
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__scalar_opt.rs
