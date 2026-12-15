// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l213__mv_algebra.rs bytes=3610 sha256=92e8c2204e50b81d13c669dd2da145b4cae2740cf1de70c8aa2600d62eb2c97a
//! # L213 — MV-Algebras (Łukasiewicz [0,1]-Valued Logic)
//!
//! An MV-algebra is the algebraic semantics of Łukasiewicz [0,1]-valued logic.
//! It is an algebra (A, ⊕, ¬, 0) satisfying:
//! - (A, ⊕, 0) is a commutative monoid
//! - ¬¬x = x
//! - x ⊕ ¬0 = ¬0  (where 1 = ¬0)
//! - ¬(¬x ⊕ y) ⊕ y = ¬(¬y ⊕ x) ⊕ x  (Łukasiewicz axiom)
//!
//! ## Tower bridges
//! ```text
//! down → L211 (Łukasiewicz 3-valued: finite subalgebra)
//! up   → L217 (BL-algebras generalize MV-algebras)
//! ```

use serde::{Deserialize, Serialize};

/// An element of the standard MV-algebra [0,1].
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct MvValue(pub f64);

impl MvValue {
    pub fn new(v: f64) -> Self {
        MvValue(v.max(0.0).min(1.0))
    }

    /// MV-negation: ¬x = 1 - x.
    pub fn neg(self) -> Self {
        MvValue(1.0 - self.0)
    }

    /// MV-sum: x ⊕ y = min(1, x + y).
    pub fn oplus(self, other: Self) -> Self {
        MvValue::new(self.0 + other.0)
    }

    /// MV-product: x ⊗ y = max(0, x + y - 1).
    pub fn otimes(self, other: Self) -> Self {
        MvValue::new(self.0 + other.0 - 1.0)
    }

    /// Łukasiewicz implication: x → y = min(1, 1 - x + y).
    pub fn implies(self, other: Self) -> Self {
        MvValue::new(1.0 - self.0 + other.0)
    }

    /// Lattice meet: x ∧ y = min(x, y).
    pub fn meet(self, other: Self) -> Self {
        MvValue(self.0.min(other.0))
    }

    /// Lattice join: x ∨ y = max(x, y).
    pub fn join(self, other: Self) -> Self {
        MvValue(self.0.max(other.0))
    }

    /// Chang distance: d(x, y) = |x - y|.
    pub fn distance(self, other: Self) -> f64 {
        (self.0 - other.0).abs()
    }

    /// Is designated (= 1)?
    pub fn is_designated(self) -> bool {
        (self.0 - 1.0).abs() < 1e-10
    }
}

/// Verify the Łukasiewicz axiom: ¬(¬x ⊕ y) ⊕ y = ¬(¬y ⊕ x) ⊕ x.
pub fn verify_luk_axiom(x: MvValue, y: MvValue) -> bool {
    let lhs = x.neg().oplus(y).neg().oplus(y);
    let rhs = y.neg().oplus(x).neg().oplus(x);
    (lhs.0 - rhs.0).abs() < 1e-10
}

/// McNaughton's theorem: every continuous, piecewise-linear function
/// f: [0,1]^n → [0,1] with integer coefficients is an MV-term.
/// This computes a 1D McNaughton function from breakpoints.
pub fn mcnaughton_1d(breakpoints: &[(f64, f64)], x: f64) -> MvValue {
    if breakpoints.len() < 2 {
        return MvValue::new(0.0);
    }
    for w in breakpoints.windows(2) {
        let (x0, y0) = w[0];
        let (x1, y1) = w[1];
        if x >= x0 && x <= x1 {
            let t = (x - x0) / (x1 - x0);
            return MvValue::new(y0 + t * (y1 - y0));
        }
    }
    MvValue::new(breakpoints.last().unwrap().1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_negation() {
        let x = MvValue::new(0.3);
        assert!((x.neg().neg().0 - x.0).abs() < 1e-10);
    }

    #[test]
    fn test_luk_axiom() {
        for &xv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
            for &yv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
                assert!(verify_luk_axiom(MvValue(xv), MvValue(yv)));
            }
        }
    }

    #[test]
    fn test_oplus_otimes_duality() {
        let x = MvValue::new(0.6);
        let y = MvValue::new(0.7);
        // x ⊗ y = ¬(¬x ⊕ ¬y)
        let otimes = x.otimes(y);
        let dual = x.neg().oplus(y.neg()).neg();
        assert!((otimes.0 - dual.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l213__mv_algebra.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mv_algebra.rs bytes=2353 sha256=9184eb338e4483a21c4a4908e2cb5c1fcbab94f8753edadf468d7d58e3a2075e

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct MvValue(pub f64);

impl MvValue {
    pub fn new(v: f64) -> Self {
        MvValue(v.max(0.0).min(1.0))
    }

    pub fn neg(self) -> Self {
        MvValue(1.0 - self.0)
    }

    pub fn oplus(self, other: Self) -> Self {
        MvValue::new(self.0 + other.0)
    }

    pub fn otimes(self, other: Self) -> Self {
        MvValue::new(self.0 + other.0 - 1.0)
    }

    pub fn implies(self, other: Self) -> Self {
        MvValue::new(1.0 - self.0 + other.0)
    }

    pub fn meet(self, other: Self) -> Self {
        MvValue(self.0.min(other.0))
    }

    pub fn join(self, other: Self) -> Self {
        MvValue(self.0.max(other.0))
    }

    pub fn distance(self, other: Self) -> f64 {
        (self.0 - other.0).abs()
    }

    pub fn is_designated(self) -> bool {
        (self.0 - 1.0).abs() < 1e-10
    }
}

pub fn verify_luk_axiom(x: MvValue, y: MvValue) -> bool {
    let lhs = x.neg().oplus(y).neg().oplus(y);
    let rhs = y.neg().oplus(x).neg().oplus(x);
    (lhs.0 - rhs.0).abs() < 1e-10
}

pub fn mcnaughton_1d(breakpoints: &[(f64, f64)], x: f64) -> MvValue {
    if breakpoints.len() < 2 {
        return MvValue::new(0.0);
    }
    for w in breakpoints.windows(2) {
        let (x0, y0) = w[0];
        let (x1, y1) = w[1];
        if x >= x0 && x <= x1 {
            let t = (x - x0) / (x1 - x0);
            return MvValue::new(y0 + t * (y1 - y0));
        }
    }
    MvValue::new(breakpoints.last().unwrap().1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_negation() {
        let x = MvValue::new(0.3);
        assert!((x.neg().neg().0 - x.0).abs() < 1e-10);
    }

    #[test]
    fn test_luk_axiom() {
        for &xv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
            for &yv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
                assert!(verify_luk_axiom(MvValue(xv), MvValue(yv)));
            }
        }
    }

    #[test]
    fn test_oplus_otimes_duality() {
        let x = MvValue::new(0.6);
        let y = MvValue::new(0.7);
        let otimes = x.otimes(y);
        let dual = x.neg().oplus(y.neg()).neg();
        assert!((otimes.0 - dual.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__mv_algebra.rs
