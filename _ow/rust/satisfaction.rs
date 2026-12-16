// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l223__satisfaction.rs bytes=3724 sha256=e133c2a1dd048278809bfa918ebe48790de771a82df9d858d74424ad471640ea
//! # L223 — Satisfaction Relation (Tarski)
//!
//! The satisfaction relation M ⊨ φ[a] — Tarski's recursive definition
//! of truth in a structure. This is the operator that connects
//! syntax (formulas) to semantics (structures).
//!
//! ## Tower bridges
//! ```text
//! down → L221 (signatures), L222 (structures)
//! up   → L224 (elementary equivalence), L225 (ultraproduct)
//! ```

use serde::{Deserialize, Serialize};

/// A first-order formula (abstract syntax).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Formula {
    /// Atomic: R(t₁, ..., tₙ).
    Atom { relation: String, terms: Vec<Term> },
    /// Equality: t₁ = t₂.
    Eq(Box<Term>, Box<Term>),
    /// Negation: ¬φ.
    Not(Box<Formula>),
    /// Conjunction: φ ∧ ψ.
    And(Box<Formula>, Box<Formula>),
    /// Disjunction: φ ∨ ψ.
    Or(Box<Formula>, Box<Formula>),
    /// Implication: φ → ψ.
    Implies(Box<Formula>, Box<Formula>),
    /// Universal: ∀x.φ.
    ForAll(String, Box<Formula>),
    /// Existential: ∃x.φ.
    Exists(String, Box<Formula>),
}

/// A first-order term.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Term {
    /// Variable.
    Var(String),
    /// Constant.
    Const(String),
    /// Function application: f(t₁, ..., tₙ).
    App(String, Vec<Term>),
}

/// Quantifier depth of a formula.
pub fn quantifier_depth(formula: &Formula) -> usize {
    match formula {
        Formula::Atom { .. } | Formula::Eq(_, _) => 0,
        Formula::Not(f) => quantifier_depth(f),
        Formula::And(f, g) | Formula::Or(f, g) | Formula::Implies(f, g) => {
            quantifier_depth(f).max(quantifier_depth(g))
        }
        Formula::ForAll(_, f) | Formula::Exists(_, f) => 1 + quantifier_depth(f),
    }
}

/// Count free variables in a formula.
pub fn free_variables(formula: &Formula) -> Vec<String> {
    match formula {
        Formula::Atom { terms, .. } => terms.iter().flat_map(term_vars).collect(),
        Formula::Eq(t1, t2) => {
            let mut v = term_vars(t1);
            v.extend(term_vars(t2));
            v
        }
        Formula::Not(f) => free_variables(f),
        Formula::And(f, g) | Formula::Or(f, g) | Formula::Implies(f, g) => {
            let mut v = free_variables(f);
            v.extend(free_variables(g));
            v
        }
        Formula::ForAll(x, f) | Formula::Exists(x, f) => {
            free_variables(f).into_iter().filter(|v| v != x).collect()
        }
    }
}

fn term_vars(t: &Term) -> Vec<String> {
    match t {
        Term::Var(x) => vec![x.clone()],
        Term::Const(_) => vec![],
        Term::App(_, ts) => ts.iter().flat_map(term_vars).collect(),
    }
}

/// Is the formula a sentence (no free variables)?
pub fn is_sentence(formula: &Formula) -> bool {
    free_variables(formula).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quantifier_depth() {
        let phi = Formula::ForAll(
            "x".into(),
            Box::new(Formula::Exists(
                "y".into(),
                Box::new(Formula::Atom {
                    relation: "R".into(),
                    terms: vec![Term::Var("x".into()), Term::Var("y".into())],
                }),
            )),
        );
        assert_eq!(quantifier_depth(&phi), 2);
    }

    #[test]
    fn test_sentence() {
        let phi = Formula::ForAll(
            "x".into(),
            Box::new(Formula::Atom {
                relation: "P".into(),
                terms: vec![Term::Var("x".into())],
            }),
        );
        assert!(is_sentence(&phi));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l223__satisfaction.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__satisfaction.rs bytes=2774 sha256=45ba646cb9e9f39a38a84d0631feb2d55e6ee83a3b5284a52231cd324285adde

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Formula {
    Atom { relation: String, terms: Vec<Term> },
    Eq(Box<Term>, Box<Term>),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    ForAll(String, Box<Formula>),
    Exists(String, Box<Formula>),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Const(String),
    App(String, Vec<Term>),
}

pub fn quantifier_depth(formula: &Formula) -> usize {
    match formula {
        Formula::Atom { .. } | Formula::Eq(_, _) => 0,
        Formula::Not(f) => quantifier_depth(f),
        Formula::And(f, g) | Formula::Or(f, g) | Formula::Implies(f, g) => {
            quantifier_depth(f).max(quantifier_depth(g))
        }
        Formula::ForAll(_, f) | Formula::Exists(_, f) => 1 + quantifier_depth(f),
    }
}

pub fn free_variables(formula: &Formula) -> Vec<String> {
    match formula {
        Formula::Atom { terms, .. } => terms.iter().flat_map(term_vars).collect(),
        Formula::Eq(t1, t2) => {
            let mut v = term_vars(t1);
            v.extend(term_vars(t2));
            v
        }
        Formula::Not(f) => free_variables(f),
        Formula::And(f, g) | Formula::Or(f, g) | Formula::Implies(f, g) => {
            let mut v = free_variables(f);
            v.extend(free_variables(g));
            v
        }
        Formula::ForAll(x, f) | Formula::Exists(x, f) => {
            free_variables(f).into_iter().filter(|v| v != x).collect()
        }
    }
}

fn term_vars(t: &Term) -> Vec<String> {
    match t {
        Term::Var(x) => vec![x.clone()],
        Term::Const(_) => vec![],
        Term::App(_, ts) => ts.iter().flat_map(term_vars).collect(),
    }
}

pub fn is_sentence(formula: &Formula) -> bool {
    free_variables(formula).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quantifier_depth() {
        let phi = Formula::ForAll(
            "x".into(),
            Box::new(Formula::Exists(
                "y".into(),
                Box::new(Formula::Atom {
                    relation: "R".into(),
                    terms: vec![Term::Var("x".into()), Term::Var("y".into())],
                }),
            )),
        );
        assert_eq!(quantifier_depth(&phi), 2);
    }

    #[test]
    fn test_sentence() {
        let phi = Formula::ForAll(
            "x".into(),
            Box::new(Formula::Atom {
                relation: "P".into(),
                terms: vec![Term::Var("x".into())],
            }),
        );
        assert!(is_sentence(&phi));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__satisfaction.rs
