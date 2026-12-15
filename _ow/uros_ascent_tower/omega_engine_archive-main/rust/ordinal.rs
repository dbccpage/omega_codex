// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l251__ordinal.rs bytes=4981 sha256=f664fd4a9ab55ec5e6878889d3c52fda9d15c1c43b64daf39d18e12798e381da
//! # L251 — Ordinal Arithmetic
//!
//! Transfinite ordinals: the order types of well-ordered sets.
//! - 0, 1, 2, ..., ω, ω+1, ..., ω·2, ..., ω², ..., ω^ω, ..., ε₀
//! - Successor: α + 1
//! - Limit: sup{α_n}
//! - Cantor Normal Form: α = ω^β₁·c₁ + ω^β₂·c₂ + ... (β₁ > β₂ > ...)
//!
//! ## Tower bridges
//! ```text
//! down → L005 (arithmetic: extends natural number arithmetic to transfinite)
//! up   → L252 (cardinal arithmetic), L256 (transfinite induction)
//! ```

use serde::{Deserialize, Serialize};
use std::fmt;

/// A countable ordinal in Cantor Normal Form.
///
/// α = ω^e₁·c₁ + ω^e₂·c₂ + ... + ω^eₖ·cₖ
/// where e₁ > e₂ > ... > eₖ and each cᵢ > 0.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ordinal {
    /// Terms (exponent, coefficient) in decreasing order of exponent.
    pub terms: Vec<(Box<Ordinal>, u64)>,
}

impl Ordinal {
    /// The ordinal 0.
    pub fn zero() -> Self {
        Ordinal { terms: vec![] }
    }

    /// A finite ordinal n.
    pub fn finite(n: u64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        Ordinal {
            terms: vec![(Box::new(Self::zero()), n)],
        }
    }

    /// ω (the first infinite ordinal).
    pub fn omega() -> Self {
        Ordinal {
            terms: vec![(Box::new(Self::finite(1)), 1)],
        }
    }

    /// ω^α.
    pub fn omega_power(alpha: Ordinal) -> Self {
        Ordinal {
            terms: vec![(Box::new(alpha), 1)],
        }
    }

    /// Check if this ordinal is zero.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Check if this ordinal is finite.
    pub fn is_finite(&self) -> bool {
        self.terms.len() <= 1 && self.terms.first().map(|(e, _)| e.is_zero()).unwrap_or(true)
    }

    /// Check if this is a limit ordinal (not successor, not zero).
    pub fn is_limit(&self) -> bool {
        if self.is_zero() {
            return false;
        }
        // A limit ordinal has its last term with exponent > 0
        self.terms
            .last()
            .map(|(e, _)| !e.is_zero())
            .unwrap_or(false)
    }

    /// Check if this is a successor ordinal.
    pub fn is_successor(&self) -> bool {
        !self.is_zero() && !self.is_limit()
    }

    /// Successor: α + 1.
    pub fn successor(&self) -> Self {
        if self.is_zero() {
            return Self::finite(1);
        }
        let mut terms = self.terms.clone();
        // If the last term has exponent 0, increment its coefficient
        if let Some(last) = terms.last_mut() {
            if last.0.is_zero() {
                last.1 += 1;
                return Ordinal { terms };
            }
        }
        // Otherwise add ω⁰·1
        terms.push((Box::new(Self::zero()), 1));
        Ordinal { terms }
    }

    /// The value if finite, None otherwise.
    pub fn to_u64(&self) -> Option<u64> {
        if self.is_finite() {
            Some(self.terms.first().map(|(_, c)| *c).unwrap_or(0))
        } else {
            None
        }
    }

    /// ε₀ = ω^ω^ω^... (the first fixed point of α ↦ ω^α).
    pub fn epsilon_0() -> Self {
        // Represented as ω^(ω^(ω^1)) — 3 levels as approximation
        let omega = Self::omega();
        Self::omega_power(Self::omega_power(omega))
    }
}

impl fmt::Display for Ordinal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let parts: Vec<String> = self
            .terms
            .iter()
            .map(|(e, c)| {
                if e.is_zero() {
                    format!("{}", c)
                } else if *c == 1 {
                    format!("ω^{}", e)
                } else {
                    format!("ω^{}·{}", e, c)
                }
            })
            .collect();
        write!(f, "{}", parts.join(" + "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_finite() {
        let n = Ordinal::finite(5);
        assert!(n.is_finite());
        assert_eq!(n.to_u64(), Some(5));
        assert!(n.is_successor());
    }

    #[test]
    fn test_omega_is_limit() {
        let w = Ordinal::omega();
        assert!(w.is_limit());
        assert!(!w.is_finite());
        assert!(!w.is_successor());
    }

    #[test]
    fn test_successor() {
        let w = Ordinal::omega();
        let ws = w.successor();
        assert!(ws.is_successor());
        assert!(!ws.is_limit());
    }

    #[test]
    fn test_display() {
        assert_eq!(format!("{}", Ordinal::zero()), "0");
        assert_eq!(format!("{}", Ordinal::finite(3)), "3");
        assert_eq!(format!("{}", Ordinal::omega()), "ω^1");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l251__ordinal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ordinal.rs bytes=3518 sha256=0c7fa17fbec144dd21036188608753a860363624076aedca7a5a1b62e16b6a67

use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ordinal {
    pub terms: Vec<(Box<Ordinal>, u64)>,
}

impl Ordinal {
    pub fn zero() -> Self {
        Ordinal { terms: vec![] }
    }

    pub fn finite(n: u64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        Ordinal {
            terms: vec![(Box::new(Self::zero()), n)],
        }
    }

    pub fn omega() -> Self {
        Ordinal {
            terms: vec![(Box::new(Self::finite(1)), 1)],
        }
    }

    pub fn omega_power(alpha: Ordinal) -> Self {
        Ordinal {
            terms: vec![(Box::new(alpha), 1)],
        }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn is_finite(&self) -> bool {
        self.terms.len() <= 1 && self.terms.first().map(|(e, _)| e.is_zero()).unwrap_or(true)
    }

    pub fn is_limit(&self) -> bool {
        if self.is_zero() {
            return false;
        }
        self.terms
            .last()
            .map(|(e, _)| !e.is_zero())
            .unwrap_or(false)
    }

    pub fn is_successor(&self) -> bool {
        !self.is_zero() && !self.is_limit()
    }

    pub fn successor(&self) -> Self {
        if self.is_zero() {
            return Self::finite(1);
        }
        let mut terms = self.terms.clone();
        if let Some(last) = terms.last_mut() {
            if last.0.is_zero() {
                last.1 += 1;
                return Ordinal { terms };
            }
        }
        terms.push((Box::new(Self::zero()), 1));
        Ordinal { terms }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.is_finite() {
            Some(self.terms.first().map(|(_, c)| *c).unwrap_or(0))
        } else {
            None
        }
    }

    pub fn epsilon_0() -> Self {
        let omega = Self::omega();
        Self::omega_power(Self::omega_power(omega))
    }
}

impl fmt::Display for Ordinal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let parts: Vec<String> = self
            .terms
            .iter()
            .map(|(e, c)| {
                if e.is_zero() {
                    format!("{}", c)
                } else if *c == 1 {
                    format!("ω^{}", e)
                } else {
                    format!("ω^{}·{}", e, c)
                }
            })
            .collect();
        write!(f, "{}", parts.join(" + "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_finite() {
        let n = Ordinal::finite(5);
        assert!(n.is_finite());
        assert_eq!(n.to_u64(), Some(5));
        assert!(n.is_successor());
    }

    #[test]
    fn test_omega_is_limit() {
        let w = Ordinal::omega();
        assert!(w.is_limit());
        assert!(!w.is_finite());
        assert!(!w.is_successor());
    }

    #[test]
    fn test_successor() {
        let w = Ordinal::omega();
        let ws = w.successor();
        assert!(ws.is_successor());
        assert!(!ws.is_limit());
    }

    #[test]
    fn test_display() {
        assert_eq!(format!("{}", Ordinal::zero()), "0");
        assert_eq!(format!("{}", Ordinal::finite(3)), "3");
        assert_eq!(format!("{}", Ordinal::omega()), "ω^1");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ordinal.rs
