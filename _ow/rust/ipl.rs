// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l231__ipl.rs bytes=4902 sha256=d95225eb45d9efeab36e3c04c44a4ba98cd9665fb5f3a34f5ac71bc53a4737c7
//! # L231 — Intuitionistic Propositional Logic (BHK Interpretation)
//!
//! IPL differs from classical logic in:
//! - No law of excluded middle: ¬(p ∨ ¬p)
//! - No double negation elimination: ¬¬p ↛ p
//! - Implication is primitive (not definable from ∧, ∨, ¬)
//! - Semantics: BHK (Brouwer-Heyting-Kolmogorov)
//!
//! A proof of p → q is a construction that transforms any proof of p
//! into a proof of q.
//!
//! ## Tower bridges
//! ```text
//! down → L033 (Heyting algebra: algebraic semantics of IPL)
//! up   → L232 (Kripke semantics for IPL), L241 (Heyting algebra bridge)
//! ```

use serde::{Deserialize, Serialize};

/// An IPL formula.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum IplFormula {
    Atom(String),
    Top,                                       // ⊤
    Bottom,                                    // ⊥
    And(Box<IplFormula>, Box<IplFormula>),     // ∧
    Or(Box<IplFormula>, Box<IplFormula>),      // ∨
    Implies(Box<IplFormula>, Box<IplFormula>), // →
    Not(Box<IplFormula>),                      // ¬ (sugar for → ⊥)
}

impl IplFormula {
    /// Desugar ¬φ as φ → ⊥.
    pub fn desugar(self) -> Self {
        match self {
            IplFormula::Not(f) => IplFormula::Implies(f, Box::new(IplFormula::Bottom)),
            IplFormula::And(a, b) => IplFormula::And(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Or(a, b) => IplFormula::Or(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Implies(a, b) => {
                IplFormula::Implies(Box::new(a.desugar()), Box::new(b.desugar()))
            }
            other => other,
        }
    }

    /// Formula complexity (number of connectives).
    pub fn complexity(&self) -> usize {
        match self {
            IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => 0,
            IplFormula::Not(f) => 1 + f.complexity(),
            IplFormula::And(a, b) | IplFormula::Or(a, b) | IplFormula::Implies(a, b) => {
                1 + a.complexity() + b.complexity()
            }
        }
    }

    /// Is this formula classically valid but NOT intuitionistically valid?
    /// Returns true for formulas like p ∨ ¬p, ¬¬p → p.
    pub fn is_classical_only(&self) -> bool {
        match self {
            // p ∨ ¬p pattern
            IplFormula::Or(a, b) => {
                matches!(b.as_ref(), IplFormula::Not(c) if c.as_ref() == a.as_ref())
            }
            // ¬¬p → p pattern
            IplFormula::Implies(a, b) => {
                if let IplFormula::Not(inner) = a.as_ref() {
                    if let IplFormula::Not(c) = inner.as_ref() {
                        return c.as_ref() == b.as_ref();
                    }
                }
                false
            }
            _ => false,
        }
    }
}

/// The Gödel-Gentzen double negation translation: embed CPC into IPC.
///
/// φ^N = ¬¬φ for atoms, (φ ∧ ψ)^N = φ^N ∧ ψ^N, etc.
/// Theorem: CPC ⊢ φ iff IPC ⊢ φ^N.
pub fn double_negation_translate(f: &IplFormula) -> IplFormula {
    match f {
        IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(f.clone()))))
        }
        IplFormula::And(a, b) => IplFormula::And(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Or(a, b) => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(IplFormula::Or(
                Box::new(double_negation_translate(a)),
                Box::new(double_negation_translate(b)),
            )))))
        }
        IplFormula::Implies(a, b) => IplFormula::Implies(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Not(a) => IplFormula::Not(Box::new(double_negation_translate(a))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_excluded_middle_is_classical_only() {
        let p = IplFormula::Atom("p".into());
        let em = IplFormula::Or(Box::new(p.clone()), Box::new(IplFormula::Not(Box::new(p))));
        assert!(em.is_classical_only());
    }

    #[test]
    fn test_desugar_negation() {
        let not_p = IplFormula::Not(Box::new(IplFormula::Atom("p".into())));
        let desugared = not_p.desugar();
        assert!(matches!(desugared, IplFormula::Implies(_, b) if *b == IplFormula::Bottom));
    }

    #[test]
    fn test_complexity() {
        let f = IplFormula::Implies(
            Box::new(IplFormula::Atom("p".into())),
            Box::new(IplFormula::Atom("q".into())),
        );
        assert_eq!(f.complexity(), 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l231__ipl.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ipl.rs bytes=3765 sha256=0cb89929c60c07684df6779b8b0d5c5641a4fd7ee927a48bc8595e69d816ade7

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum IplFormula {
    Atom(String),
    Top,                                       // ⊤
    Bottom,                                    // ⊥
    And(Box<IplFormula>, Box<IplFormula>),     // ∧
    Or(Box<IplFormula>, Box<IplFormula>),      // ∨
    Implies(Box<IplFormula>, Box<IplFormula>), // →
    Not(Box<IplFormula>),                      // ¬ (sugar for → ⊥)
}

impl IplFormula {
    pub fn desugar(self) -> Self {
        match self {
            IplFormula::Not(f) => IplFormula::Implies(f, Box::new(IplFormula::Bottom)),
            IplFormula::And(a, b) => IplFormula::And(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Or(a, b) => IplFormula::Or(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Implies(a, b) => {
                IplFormula::Implies(Box::new(a.desugar()), Box::new(b.desugar()))
            }
            other => other,
        }
    }

    pub fn complexity(&self) -> usize {
        match self {
            IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => 0,
            IplFormula::Not(f) => 1 + f.complexity(),
            IplFormula::And(a, b) | IplFormula::Or(a, b) | IplFormula::Implies(a, b) => {
                1 + a.complexity() + b.complexity()
            }
        }
    }

    pub fn is_classical_only(&self) -> bool {
        match self {
            IplFormula::Or(a, b) => {
                matches!(b.as_ref(), IplFormula::Not(c) if c.as_ref() == a.as_ref())
            }
            IplFormula::Implies(a, b) => {
                if let IplFormula::Not(inner) = a.as_ref() {
                    if let IplFormula::Not(c) = inner.as_ref() {
                        return c.as_ref() == b.as_ref();
                    }
                }
                false
            }
            _ => false,
        }
    }
}

pub fn double_negation_translate(f: &IplFormula) -> IplFormula {
    match f {
        IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(f.clone()))))
        }
        IplFormula::And(a, b) => IplFormula::And(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Or(a, b) => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(IplFormula::Or(
                Box::new(double_negation_translate(a)),
                Box::new(double_negation_translate(b)),
            )))))
        }
        IplFormula::Implies(a, b) => IplFormula::Implies(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Not(a) => IplFormula::Not(Box::new(double_negation_translate(a))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_excluded_middle_is_classical_only() {
        let p = IplFormula::Atom("p".into());
        let em = IplFormula::Or(Box::new(p.clone()), Box::new(IplFormula::Not(Box::new(p))));
        assert!(em.is_classical_only());
    }

    #[test]
    fn test_desugar_negation() {
        let not_p = IplFormula::Not(Box::new(IplFormula::Atom("p".into())));
        let desugared = not_p.desugar();
        assert!(matches!(desugared, IplFormula::Implies(_, b) if *b == IplFormula::Bottom));
    }

    #[test]
    fn test_complexity() {
        let f = IplFormula::Implies(
            Box::new(IplFormula::Atom("p".into())),
            Box::new(IplFormula::Atom("q".into())),
        );
        assert_eq!(f.complexity(), 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ipl.rs
