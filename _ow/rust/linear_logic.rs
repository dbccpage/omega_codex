// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l249__linear_logic.rs bytes=4682 sha256=7ff5497c1126835cdab9129036ae12b0c6d81e80fafe811a5256623f3fc40c90
//! # L249 — Linear Logic (Girard)
//!
//! Linear logic: resource-sensitive logic where assumptions are USED exactly once.
//!
//! Connectives split into:
//! - Multiplicative: ⊗ (tensor), ⅋ (par), 1, ⊥
//! - Additive: & (with), ⊕ (plus), ⊤, 0
//! - Exponential: ! (of course), ? (why not)
//!
//! The exponentials !A recovers classical logic:
//! !A means "as many copies of A as you need."
//!
//! ## Tower bridges
//! ```text
//! down → L241 (Heyting algebras: intuitionistic fragment via !)
//! up   → L250 (game semantics: Blass games for linear logic)
//! ```

use serde::{Deserialize, Serialize};

/// A linear logic formula.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LinearFormula {
    Atom(String),
    /// Linear negation: A⊥.
    Dual(Box<LinearFormula>),
    /// Multiplicative conjunction: A ⊗ B.
    Tensor(Box<LinearFormula>, Box<LinearFormula>),
    /// Multiplicative disjunction: A ⅋ B.
    Par(Box<LinearFormula>, Box<LinearFormula>),
    /// Multiplicative units.
    One, // 1
    Bottom, // ⊥
    /// Additive conjunction: A & B.
    With(Box<LinearFormula>, Box<LinearFormula>),
    /// Additive disjunction: A ⊕ B.
    Plus(Box<LinearFormula>, Box<LinearFormula>),
    /// Additive units.
    Top, // ⊤
    Zero, // 0
    /// Exponential: !A (of course — unlimited use).
    OfCourse(Box<LinearFormula>),
    /// Exponential: ?A (why not — dual of !).
    WhyNot(Box<LinearFormula>),
    /// Linear implication: A ⊸ B ≡ A⊥ ⅋ B.
    Lollipop(Box<LinearFormula>, Box<LinearFormula>),
}

impl LinearFormula {
    /// De Morgan dual: the involution (-)⊥.
    pub fn dual(&self) -> Self {
        match self {
            LinearFormula::Atom(a) => LinearFormula::Dual(Box::new(LinearFormula::Atom(a.clone()))),
            LinearFormula::Dual(a) => *a.clone(),
            LinearFormula::Tensor(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Par(a, b) => {
                LinearFormula::Tensor(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::One => LinearFormula::Bottom,
            LinearFormula::Bottom => LinearFormula::One,
            LinearFormula::With(a, b) => {
                LinearFormula::Plus(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Plus(a, b) => {
                LinearFormula::With(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Top => LinearFormula::Zero,
            LinearFormula::Zero => LinearFormula::Top,
            LinearFormula::OfCourse(a) => LinearFormula::WhyNot(Box::new(a.dual())),
            LinearFormula::WhyNot(a) => LinearFormula::OfCourse(Box::new(a.dual())),
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Tensor(Box::new(*a.clone()), Box::new(b.dual()))
            }
        }
    }

    /// Desugar linear implication: A ⊸ B = A⊥ ⅋ B.
    pub fn desugar_lollipop(&self) -> Self {
        match self {
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(*b.clone()))
            }
            other => other.clone(),
        }
    }

    /// Is this formula in the multiplicative fragment (MLL)?
    pub fn is_multiplicative(&self) -> bool {
        match self {
            LinearFormula::Atom(_) | LinearFormula::Dual(_) => true,
            LinearFormula::Tensor(a, b) | LinearFormula::Par(a, b) => {
                a.is_multiplicative() && b.is_multiplicative()
            }
            LinearFormula::One | LinearFormula::Bottom => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_dual() {
        let a = LinearFormula::Atom("A".into());
        assert_eq!(a.dual().dual(), a);
    }

    #[test]
    fn test_de_morgan_tensor_par() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let tensor = LinearFormula::Tensor(Box::new(a.clone()), Box::new(b.clone()));
        let dual = tensor.dual();
        assert!(matches!(dual, LinearFormula::Par(_, _)));
    }

    #[test]
    fn test_lollipop_desugar() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let lolli = LinearFormula::Lollipop(Box::new(a), Box::new(b));
        let desugared = lolli.desugar_lollipop();
        assert!(matches!(desugared, LinearFormula::Par(_, _)));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l249__linear_logic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__linear_logic.rs bytes=3467 sha256=4d620fbde0d133ba767e3cbcaded1eac0b82fe59df6cd224f50e9d63cf6fe4aa

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LinearFormula {
    Atom(String),
    Dual(Box<LinearFormula>),
    Tensor(Box<LinearFormula>, Box<LinearFormula>),
    Par(Box<LinearFormula>, Box<LinearFormula>),
    One, // 1
    Bottom, // ⊥
    With(Box<LinearFormula>, Box<LinearFormula>),
    Plus(Box<LinearFormula>, Box<LinearFormula>),
    Top, // ⊤
    Zero, // 0
    OfCourse(Box<LinearFormula>),
    WhyNot(Box<LinearFormula>),
    Lollipop(Box<LinearFormula>, Box<LinearFormula>),
}

impl LinearFormula {
    pub fn dual(&self) -> Self {
        match self {
            LinearFormula::Atom(a) => LinearFormula::Dual(Box::new(LinearFormula::Atom(a.clone()))),
            LinearFormula::Dual(a) => *a.clone(),
            LinearFormula::Tensor(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Par(a, b) => {
                LinearFormula::Tensor(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::One => LinearFormula::Bottom,
            LinearFormula::Bottom => LinearFormula::One,
            LinearFormula::With(a, b) => {
                LinearFormula::Plus(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Plus(a, b) => {
                LinearFormula::With(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Top => LinearFormula::Zero,
            LinearFormula::Zero => LinearFormula::Top,
            LinearFormula::OfCourse(a) => LinearFormula::WhyNot(Box::new(a.dual())),
            LinearFormula::WhyNot(a) => LinearFormula::OfCourse(Box::new(a.dual())),
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Tensor(Box::new(*a.clone()), Box::new(b.dual()))
            }
        }
    }

    pub fn desugar_lollipop(&self) -> Self {
        match self {
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(*b.clone()))
            }
            other => other.clone(),
        }
    }

    pub fn is_multiplicative(&self) -> bool {
        match self {
            LinearFormula::Atom(_) | LinearFormula::Dual(_) => true,
            LinearFormula::Tensor(a, b) | LinearFormula::Par(a, b) => {
                a.is_multiplicative() && b.is_multiplicative()
            }
            LinearFormula::One | LinearFormula::Bottom => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_dual() {
        let a = LinearFormula::Atom("A".into());
        assert_eq!(a.dual().dual(), a);
    }

    #[test]
    fn test_de_morgan_tensor_par() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let tensor = LinearFormula::Tensor(Box::new(a.clone()), Box::new(b.clone()));
        let dual = tensor.dual();
        assert!(matches!(dual, LinearFormula::Par(_, _)));
    }

    #[test]
    fn test_lollipop_desugar() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let lolli = LinearFormula::Lollipop(Box::new(a), Box::new(b));
        let desugared = lolli.desugar_lollipop();
        assert!(matches!(desugared, LinearFormula::Par(_, _)));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__linear_logic.rs
