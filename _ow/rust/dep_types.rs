// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l047__dep_types.rs bytes=2648 sha256=e1c7b4254049503858248dfc074832cdd5870ef6a6046938508a116093d6f6a1
//! # L047 — Dependent Types
//! status: Coal
//! Dependent types: types that depend on terms. Foundation of Lean4 / HoTT.
//! The Pi type Π(x:A).B(x) = "for all x in A, a term of type B(x)".
//! Tower: down → l046 (simple types), up → l161 (HoTT/univalence), L_lean4_proof

/// Universe levels: Type₀ : Type₁ : Type₂ : ...
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Universe(pub u32);

/// A dependent type: a type that may depend on a value.
#[derive(Debug, Clone)]
pub enum DepTy {
    Universe(Universe),
    Pi {
        var: String,
        domain: Box<DepTy>,
        codomain: Box<DepTy>,
    },
    Sigma {
        var: String,
        first: Box<DepTy>,
        second: Box<DepTy>,
    },
    Id {
        ty: Box<DepTy>,
        lhs: String,
        rhs: String,
    }, // identity/path type
    Base(String),
}

impl DepTy {
    pub fn pi(var: &str, dom: DepTy, cod: DepTy) -> Self {
        DepTy::Pi {
            var: var.to_string(),
            domain: Box::new(dom),
            codomain: Box::new(cod),
        }
    }
    pub fn sigma(var: &str, fst: DepTy, snd: DepTy) -> Self {
        DepTy::Sigma {
            var: var.to_string(),
            first: Box::new(fst),
            second: Box::new(snd),
        }
    }
    /// Path type: Id_A(a,b) — the type of proofs that a=b.
    pub fn path_type(ty: DepTy, a: &str, b: &str) -> Self {
        DepTy::Id {
            ty: Box::new(ty),
            lhs: a.to_string(),
            rhs: b.to_string(),
        }
    }
    /// Is this type a proposition (proof-irrelevant)?
    pub fn is_prop(&self) -> bool {
        matches!(self, DepTy::Id { .. }) // identity types are propositions in HoTT
    }
}

/// Curry-Howard: propositions as types, proofs as terms.
/// P is provable ↔ there exists a term of type P.
pub fn is_inhabited(ty: &DepTy) -> Option<bool> {
    match ty {
        DepTy::Universe(_) => Some(true), // Type is always inhabited (by any type)
        DepTy::Base(s) if s == "False" => Some(false), // ⊥ has no proof
        DepTy::Base(_) => None,           // unknown
        DepTy::Pi { .. } => None,         // depends on domain/codomain
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_pi_type() {
        let ty = DepTy::pi("x", DepTy::Base("ℕ".into()), DepTy::Base("Prop".into()));
        assert!(matches!(ty, DepTy::Pi { .. }));
    }
    #[test]
    fn test_false_uninhabited() {
        assert_eq!(is_inhabited(&DepTy::Base("False".into())), Some(false));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l047__dep_types.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dep_types.rs bytes=2016 sha256=6023e4b2011316c76bdc5d871c2232e70236cd88fd02478db77aa91d6aa7c6b5

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Universe(pub u32);

#[derive(Debug, Clone)]
pub enum DepTy {
    Universe(Universe),
    Pi {
        var: String,
        domain: Box<DepTy>,
        codomain: Box<DepTy>,
    },
    Sigma {
        var: String,
        first: Box<DepTy>,
        second: Box<DepTy>,
    },
    Id {
        ty: Box<DepTy>,
        lhs: String,
        rhs: String,
    }, // identity/path type
    Base(String),
}

impl DepTy {
    pub fn pi(var: &str, dom: DepTy, cod: DepTy) -> Self {
        DepTy::Pi {
            var: var.to_string(),
            domain: Box::new(dom),
            codomain: Box::new(cod),
        }
    }
    pub fn sigma(var: &str, fst: DepTy, snd: DepTy) -> Self {
        DepTy::Sigma {
            var: var.to_string(),
            first: Box::new(fst),
            second: Box::new(snd),
        }
    }
    pub fn path_type(ty: DepTy, a: &str, b: &str) -> Self {
        DepTy::Id {
            ty: Box::new(ty),
            lhs: a.to_string(),
            rhs: b.to_string(),
        }
    }
    pub fn is_prop(&self) -> bool {
        matches!(self, DepTy::Id { .. }) // identity types are propositions in HoTT
    }
}

pub fn is_inhabited(ty: &DepTy) -> Option<bool> {
    match ty {
        DepTy::Universe(_) => Some(true), // Type is always inhabited (by any type)
        DepTy::Base(s) if s == "False" => Some(false), // ⊥ has no proof
        DepTy::Base(_) => None,           // unknown
        DepTy::Pi { .. } => None,         // depends on domain/codomain
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_pi_type() {
        let ty = DepTy::pi("x", DepTy::Base("ℕ".into()), DepTy::Base("Prop".into()));
        assert!(matches!(ty, DepTy::Pi { .. }));
    }
    #[test]
    fn test_false_uninhabited() {
        assert_eq!(is_inhabited(&DepTy::Base("False".into())), Some(false));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dep_types.rs
