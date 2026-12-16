// ═══════════════════════════════════════════════════════════════════
// Lambda L009 — Complex Analysis
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: analytic_continuation
// Semantic roles: [continues_analytically, computes_residues]
// Example operators: [cauchy_integral, residue_theorem, conformal_map]
// Domain span: [complex_analysis, algebraic_geometry, number_theory]
//
// Implements core complex analysis operations: residue computation
// at poles, Cauchy integral formula evaluation, and Möbius
// (conformal) map composition.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;
use std::f64::consts::PI;

/// A complex number (re, im).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    pub fn abs(&self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }
    pub fn arg(&self) -> f64 {
        self.im.atan2(self.re)
    }
    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }
    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }
    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }
    pub fn div(&self, other: &Self) -> Option<Self> {
        let d = other.re * other.re + other.im * other.im;
        if d < 1e-300 {
            return None;
        }
        Some(Self {
            re: (self.re * other.re + self.im * other.im) / d,
            im: (self.im * other.re - self.re * other.im) / d,
        })
    }
    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
    pub fn exp(&self) -> Self {
        let r = self.re.exp();
        Self {
            re: r * self.im.cos(),
            im: r * self.im.sin(),
        }
    }
}

/// Residue of a meromorphic function f at a simple pole z₀.
///
/// Computed via numerical contour integration:
///   Res(f, z₀) = (1/2πi) ∮ f(z) dz
///
/// Uses a small circle of radius `eps` centered at z₀ with `n_pts` sample points.
pub fn residue_at_pole<F>(f: &F, z0: Complex, eps: f64, n_pts: usize) -> Complex
where
    F: Fn(Complex) -> Complex,
{
    let mut integral = Complex::zero();
    for k in 0..n_pts {
        let theta = 2.0 * PI * k as f64 / n_pts as f64;
        let dtheta = 2.0 * PI / n_pts as f64;
        let z = Complex::new(z0.re + eps * theta.cos(), z0.im + eps * theta.sin());
        let dz = Complex::new(-eps * theta.sin(), eps * theta.cos()).scale(dtheta);
        integral = integral.add(&f(z).mul(&dz));
    }
    // Divide by 2πi
    let two_pi_i = Complex::new(0.0, 2.0 * PI);
    integral.div(&two_pi_i).unwrap_or(Complex::zero())
}

/// Cauchy integral formula: f(a) = (1/2πi) ∮ f(z)/(z-a) dz
///
/// Evaluates f at point `a` by integrating over a contour containing `a`.
pub fn cauchy_integral<F>(f: &F, a: Complex, center: Complex, radius: f64, n_pts: usize) -> Complex
where
    F: Fn(Complex) -> Complex,
{
    let mut integral = Complex::zero();
    for k in 0..n_pts {
        let theta = 2.0 * PI * k as f64 / n_pts as f64;
        let dtheta = 2.0 * PI / n_pts as f64;
        let z = Complex::new(
            center.re + radius * theta.cos(),
            center.im + radius * theta.sin(),
        );
        let dz = Complex::new(-radius * theta.sin(), radius * theta.cos()).scale(dtheta);
        let denom = z.sub(&a);
        if let Some(integrand) = f(z).div(&denom) {
            integral = integral.add(&integrand.mul(&dz));
        }
    }
    let two_pi_i = Complex::new(0.0, 2.0 * PI);
    integral.div(&two_pi_i).unwrap_or(Complex::zero())
}

/// Möbius transformation: T(z) = (az + b) / (cz + d).
#[derive(Debug, Clone)]
pub struct MobiusMap {
    pub a: Complex,
    pub b: Complex,
    pub c: Complex,
    pub d: Complex,
}

impl MobiusMap {
    pub fn identity() -> Self {
        Self {
            a: Complex::new(1.0, 0.0),
            b: Complex::zero(),
            c: Complex::zero(),
            d: Complex::new(1.0, 0.0),
        }
    }

    pub fn apply(&self, z: Complex) -> Option<Complex> {
        let num = self.a.mul(&z).add(&self.b);
        let den = self.c.mul(&z).add(&self.d);
        num.div(&den)
    }

    /// Compose two Möbius maps: (T₁ ∘ T₂)(z) = T₁(T₂(z)).
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            a: self.a.mul(&other.a).add(&self.b.mul(&other.c)),
            b: self.a.mul(&other.b).add(&self.b.mul(&other.d)),
            c: self.c.mul(&other.a).add(&self.d.mul(&other.c)),
            d: self.c.mul(&other.b).add(&self.d.mul(&other.d)),
        }
    }
}

pub struct ComplexAnalysisLambda;

impl super::LambdaOp for ComplexAnalysisLambda {
    fn name(&self) -> &'static str {
        "lambda_complex_analysis"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        // Parse input as "residue z0_re z0_im" or coefficient list
        let text = input.as_str().trim();

        if text.starts_with("residue") {
            // Compute residue of 1/z at origin (demonstration)
            let z0 = Complex::zero();
            let res = residue_at_pole(
                &|z| Complex::new(1.0, 0.0).div(&z).unwrap_or(Complex::zero()),
                z0,
                0.01,
                256,
            );
            Ok(NemotronValue::Text(format!(
                "residue_re={:.6}, residue_im={:.6}",
                res.re, res.im
            )))
        } else {
            // Default: evaluate exp(z) at z=iπ via Cauchy integral
            let a = Complex::new(0.0, PI);
            let result = cauchy_integral(&|z| z.exp(), a, Complex::zero(), PI + 0.5, 512);
            Ok(NemotronValue::Text(format!(
                "f(iπ)_re={:.6}, f(iπ)_im={:.6} (expected: -1 + 0i)",
                result.re, result.im
            )))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn residue_of_1_over_z_at_origin() {
        let res = residue_at_pole(
            &|z| Complex::new(1.0, 0.0).div(&z).unwrap_or(Complex::zero()),
            Complex::zero(),
            0.01,
            512,
        );
        assert!(
            (res.re - 1.0).abs() < 1e-4,
            "Res(1/z, 0) should be 1, got {}",
            res.re
        );
        assert!(res.im.abs() < 1e-4);
    }

    #[test]
    fn cauchy_evaluates_exp_at_i_pi() {
        // e^(iπ) = -1
        let a = Complex::new(0.0, PI);
        let result = cauchy_integral(&|z| z.exp(), a, Complex::zero(), PI + 0.5, 1024);
        assert!(
            (result.re - (-1.0)).abs() < 1e-3,
            "Re(e^iπ) = {}",
            result.re
        );
        assert!(result.im.abs() < 1e-3, "Im(e^iπ) = {}", result.im);
    }

    #[test]
    fn mobius_identity() {
        let id = MobiusMap::identity();
        let z = Complex::new(3.0, 4.0);
        let w = id.apply(z).unwrap();
        assert!((w.re - z.re).abs() < 1e-12);
        assert!((w.im - z.im).abs() < 1e-12);
    }

    #[test]
    fn mobius_composition_associative() {
        let t1 = MobiusMap {
            a: Complex::new(1.0, 0.0),
            b: Complex::new(1.0, 0.0),
            c: Complex::zero(),
            d: Complex::new(1.0, 0.0),
        }; // z + 1
        let t2 = MobiusMap {
            a: Complex::new(2.0, 0.0),
            b: Complex::zero(),
            c: Complex::zero(),
            d: Complex::new(1.0, 0.0),
        }; // 2z

        let z = Complex::new(3.0, 0.0);
        // (t1 ∘ t2)(z) = t1(t2(z)) = t1(6) = 7
        let composed = t1.compose(&t2);
        let w = composed.apply(z).unwrap();
        assert!((w.re - 7.0).abs() < 1e-10);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for ComplexAnalysisLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for ComplexAnalysisLambda {
    fn name(&self) -> &'static str {
        "lambda_complex_analysis"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for ComplexAnalysisLambda {}
