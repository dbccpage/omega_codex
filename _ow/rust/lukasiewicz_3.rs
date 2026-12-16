// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l211__lukasiewicz_3.rs bytes=3791 sha256=b470993beff136af5eb56663712f43cdbaf8810653a5a23bb3db9c2c27cc8c3d
//! # L211 — Łukasiewicz 3-Valued Logic
//!
//! Three truth values: {0, ½, 1} with connectives:
//! - ¬x = 1 - x
//! - x → y = min(1, 1 - x + y)  (Łukasiewicz implication)
//! - x ∧ y = min(x, y)
//! - x ∨ y = max(x, y)
//! - x ⊗ y = max(0, x + y - 1) (strong conjunction)
//! - x ⊕ y = min(1, x + y) (strong disjunction)
//!
//! ## Tower bridges
//! ```text
//! down → new (no prior multi-valued logic in tower)
//! up   → L212 (n-valued generalization), L213 (MV-algebras)
//! ```

use serde::{Deserialize, Serialize};

/// The three truth values in Łukasiewicz logic.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Truth3 {
    False,   // 0
    Unknown, // ½
    True,    // 1
}

impl Truth3 {
    /// Numeric value.
    pub fn value(self) -> f64 {
        match self {
            Truth3::False => 0.0,
            Truth3::Unknown => 0.5,
            Truth3::True => 1.0,
        }
    }

    /// From numeric value.
    pub fn from_value(v: f64) -> Self {
        if v < 0.25 {
            Truth3::False
        } else if v < 0.75 {
            Truth3::Unknown
        } else {
            Truth3::True
        }
    }

    /// Łukasiewicz negation: ¬x = 1 - x.
    pub fn neg(self) -> Self {
        Self::from_value(1.0 - self.value())
    }

    /// Łukasiewicz implication: x → y = min(1, 1 - x + y).
    pub fn implies(self, other: Self) -> Self {
        Self::from_value((1.0 - self.value() + other.value()).min(1.0))
    }

    /// Conjunction: x ∧ y = min(x, y).
    pub fn and(self, other: Self) -> Self {
        Self::from_value(self.value().min(other.value()))
    }

    /// Disjunction: x ∨ y = max(x, y).
    pub fn or(self, other: Self) -> Self {
        Self::from_value(self.value().max(other.value()))
    }

    /// Strong conjunction (Łukasiewicz t-norm): x ⊗ y = max(0, x + y - 1).
    pub fn strong_and(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value() - 1.0).max(0.0))
    }

    /// Strong disjunction: x ⊕ y = min(1, x + y).
    pub fn strong_or(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value()).min(1.0))
    }

    /// Is this a designated value (≥ 1)?
    pub fn is_designated(self) -> bool {
        self == Truth3::True
    }
}

/// Evaluate the tautology degree of p → p (should always be 1).
pub fn tautology_check() -> Truth3 {
    // For all truth values x: x → x = min(1, 1 - x + x) = 1
    for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
        assert_eq!(v.implies(v), Truth3::True);
    }
    Truth3::True
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_negation() {
        assert_eq!(Truth3::True.neg(), Truth3::False);
        assert_eq!(Truth3::False.neg(), Truth3::True);
        assert_eq!(Truth3::Unknown.neg(), Truth3::Unknown);
    }

    #[test]
    fn test_double_negation() {
        // Double negation holds in Łukasiewicz: ¬¬x = x
        for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
            assert_eq!(v.neg().neg(), v);
        }
    }

    #[test]
    fn test_implies_tautology() {
        // x → x = 1 for all x
        tautology_check();
    }

    #[test]
    fn test_strong_conjunction() {
        assert_eq!(Truth3::True.strong_and(Truth3::True), Truth3::True);
        assert_eq!(Truth3::Unknown.strong_and(Truth3::Unknown), Truth3::False);
    }

    #[test]
    fn test_excluded_middle_fails() {
        // x ∨ ¬x ≠ 1 for x = ½ (excluded middle fails!)
        let em = Truth3::Unknown.or(Truth3::Unknown.neg());
        assert_eq!(em, Truth3::Unknown); // ½ ∨ ½ = ½ ≠ 1
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l211__lukasiewicz_3.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lukasiewicz_3.rs bytes=2504 sha256=0947d480ef029481235f702d5afc9abf9fa2ba1aaa3012f67971df4ff45721fc

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Truth3 {
    False,   // 0
    Unknown, // ½
    True,    // 1
}

impl Truth3 {
    pub fn value(self) -> f64 {
        match self {
            Truth3::False => 0.0,
            Truth3::Unknown => 0.5,
            Truth3::True => 1.0,
        }
    }

    pub fn from_value(v: f64) -> Self {
        if v < 0.25 {
            Truth3::False
        } else if v < 0.75 {
            Truth3::Unknown
        } else {
            Truth3::True
        }
    }

    pub fn neg(self) -> Self {
        Self::from_value(1.0 - self.value())
    }

    pub fn implies(self, other: Self) -> Self {
        Self::from_value((1.0 - self.value() + other.value()).min(1.0))
    }

    pub fn and(self, other: Self) -> Self {
        Self::from_value(self.value().min(other.value()))
    }

    pub fn or(self, other: Self) -> Self {
        Self::from_value(self.value().max(other.value()))
    }

    pub fn strong_and(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value() - 1.0).max(0.0))
    }

    pub fn strong_or(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value()).min(1.0))
    }

    pub fn is_designated(self) -> bool {
        self == Truth3::True
    }
}

pub fn tautology_check() -> Truth3 {
    for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
        assert_eq!(v.implies(v), Truth3::True);
    }
    Truth3::True
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_negation() {
        assert_eq!(Truth3::True.neg(), Truth3::False);
        assert_eq!(Truth3::False.neg(), Truth3::True);
        assert_eq!(Truth3::Unknown.neg(), Truth3::Unknown);
    }

    #[test]
    fn test_double_negation() {
        for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
            assert_eq!(v.neg().neg(), v);
        }
    }

    #[test]
    fn test_implies_tautology() {
        tautology_check();
    }

    #[test]
    fn test_strong_conjunction() {
        assert_eq!(Truth3::True.strong_and(Truth3::True), Truth3::True);
        assert_eq!(Truth3::Unknown.strong_and(Truth3::Unknown), Truth3::False);
    }

    #[test]
    fn test_excluded_middle_fails() {
        let em = Truth3::Unknown.or(Truth3::Unknown.neg());
        assert_eq!(em, Truth3::Unknown); // ½ ∨ ½ = ½ ≠ 1
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lukasiewicz_3.rs
