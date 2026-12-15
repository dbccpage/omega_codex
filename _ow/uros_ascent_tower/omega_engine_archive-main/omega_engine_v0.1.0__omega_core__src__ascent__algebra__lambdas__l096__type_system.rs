//! Type System Primitives for DSL Design
//!
//! Provides the building blocks for designing type systems beyond what
//! Rust can natively express: kinds, universes, and type expressions.
//!
//! # Categorical Semantics
//!
//! - Types are objects in a category
//! - Functions are morphisms
//! - The kind system is the category of categories

use serde::{Deserialize, Serialize};

/// Universe levels (Type₀, Type₁, ..., Typeₙ)
///
/// In dependent type theory, types themselves have types:
/// - `Type₀` contains "small" types like Int, Bool, String
/// - `Type₁` contains `Type₀` (the type of small types)
/// - `Typeₙ` contains `Typeₙ₋₁`
///
/// Rust cannot express this hierarchy; we simulate it here for DSL design.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Universe {
    /// Type₀ - small types (values)
    Type0,
    /// Type₁ - large types (types of Type₀)
    Type1,
    /// Typeₙ - arbitrary universe level
    TypeN(u32),
    /// ω - universe polymorphic (placeholder)
    Omega,
}

impl Universe {
    /// Get the successor universe
    pub fn succ(&self) -> Universe {
        match self {
            Universe::Type0 => Universe::Type1,
            Universe::Type1 => Universe::TypeN(2),
            Universe::TypeN(n) => Universe::TypeN(n + 1),
            Universe::Omega => Universe::Omega,
        }
    }

    /// Check if self ≤ other in universe hierarchy
    pub fn leq(&self, other: &Universe) -> bool {
        match (self, other) {
            (Universe::Type0, _) => true,
            (Universe::Type1, Universe::Type0) => false,
            (Universe::Type1, _) => true,
            (Universe::TypeN(a), Universe::TypeN(b)) => a <= b,
            (Universe::TypeN(_), Universe::Omega) => true,
            (Universe::Omega, Universe::Omega) => true,
            _ => false,
        }
    }
}

/// Kind system (types of types)
///
/// In Haskell notation:
/// - `*` (Star) is the kind of value types
/// - `* -> *` is the kind of type constructors (e.g., List, Option)
/// - `Constraint` is the kind of type class constraints
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    /// `*` - the kind of value types (Int, Bool, etc.)
    Star,
    /// `* -> *` - type constructors
    Arrow(Box<Kind>, Box<Kind>),
    /// Constraint kinds (trait bounds)
    Constraint,
    /// Row kinds for effect systems
    Row,
    /// Universe-indexed kind
    Indexed(Universe),
}

impl Kind {
    /// Create an arrow kind: k1 -> k2
    pub fn arrow(from: Kind, to: Kind) -> Kind {
        Kind::Arrow(Box::new(from), Box::new(to))
    }

    /// The kind of unary type constructors: * -> *
    pub fn type1() -> Kind {
        Kind::arrow(Kind::Star, Kind::Star)
    }

    /// The kind of binary type constructors: * -> * -> *
    pub fn type2() -> Kind {
        Kind::arrow(Kind::Star, Kind::arrow(Kind::Star, Kind::Star))
    }

    /// Check if this is a higher-kinded type (has arrows)
    pub fn is_higher_kinded(&self) -> bool {
        matches!(self, Kind::Arrow(_, _))
    }
}

/// Type expressions for DSL design
///
/// Represents the syntax of types in a hypothetical dependent/polymorphic
/// type system. Used by the substrate-architect to design DSLs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeExpr {
    /// Type variable: α, β, etc.
    Var(String),

    /// Type constant with its kind: Int : *, List : * -> *
    Con(String, Kind),

    /// Type application: F A (e.g., List Int)
    App(Box<TypeExpr>, Box<TypeExpr>),

    /// Function type: A → B
    Arrow(Box<TypeExpr>, Box<TypeExpr>),

    /// Universal quantification: ∀α. T
    Forall(String, Kind, Box<TypeExpr>),

    /// Existential quantification: ∃α. T
    Exists(String, Kind, Box<TypeExpr>),

    /// Product type: A × B
    Product(Box<TypeExpr>, Box<TypeExpr>),

    /// Sum type: A + B
    Sum(Box<TypeExpr>, Box<TypeExpr>),

    /// Unit type: 1
    Unit,

    /// Empty type: 0
    Void,

    /// Dependent function type: Π(x:A). B(x)
    Pi(String, Box<TypeExpr>, Box<TypeExpr>),

    /// Dependent pair type: Σ(x:A). B(x)
    Sigma(String, Box<TypeExpr>, Box<TypeExpr>),

    /// Graded modality: □_r A (resource-annotated)
    Graded(
        Box<crate::ascent::lambdas::l098::graded_modal::Grade>,
        Box<TypeExpr>,
    ),

    /// Effect-annotated type: A ! E
    Effectful(
        Box<TypeExpr>,
        Box<crate::ascent::lambdas::l098::effect_system::EffectRow>,
    ),
}

impl TypeExpr {
    /// Create a simple type variable
    pub fn var(name: &str) -> TypeExpr {
        TypeExpr::Var(name.to_string())
    }

    /// Create a type constant
    pub fn con(name: &str, kind: Kind) -> TypeExpr {
        TypeExpr::Con(name.to_string(), kind)
    }

    /// Create a function type
    pub fn arrow(from: TypeExpr, to: TypeExpr) -> TypeExpr {
        TypeExpr::Arrow(Box::new(from), Box::new(to))
    }

    /// Create a type application
    pub fn app(f: TypeExpr, x: TypeExpr) -> TypeExpr {
        TypeExpr::App(Box::new(f), Box::new(x))
    }

    /// Create a universally quantified type
    pub fn forall(var: &str, kind: Kind, body: TypeExpr) -> TypeExpr {
        TypeExpr::Forall(var.to_string(), kind, Box::new(body))
    }

    /// Check if this type is monomorphic (no type variables or quantifiers)
    pub fn is_monomorphic(&self) -> bool {
        match self {
            TypeExpr::Var(_) => false,
            TypeExpr::Forall(_, _, _) => false,
            TypeExpr::Exists(_, _, _) => false,
            TypeExpr::Con(_, _) => true,
            TypeExpr::Unit => true,
            TypeExpr::Void => true,
            TypeExpr::App(f, x) => f.is_monomorphic() && x.is_monomorphic(),
            TypeExpr::Arrow(a, b) => a.is_monomorphic() && b.is_monomorphic(),
            TypeExpr::Product(a, b) => a.is_monomorphic() && b.is_monomorphic(),
            TypeExpr::Sum(a, b) => a.is_monomorphic() && b.is_monomorphic(),
            TypeExpr::Pi(_, _, _) => false,
            TypeExpr::Sigma(_, _, _) => false,
            TypeExpr::Graded(_, inner) => inner.is_monomorphic(),
            TypeExpr::Effectful(inner, _) => inner.is_monomorphic(),
        }
    }

    /// Collect free type variables
    pub fn free_vars(&self) -> Vec<String> {
        match self {
            TypeExpr::Var(x) => vec![x.clone()],
            TypeExpr::Con(_, _) | TypeExpr::Unit | TypeExpr::Void => vec![],
            TypeExpr::App(f, x) => {
                let mut vars = f.free_vars();
                vars.extend(x.free_vars());
                vars
            }
            TypeExpr::Arrow(a, b) | TypeExpr::Product(a, b) | TypeExpr::Sum(a, b) => {
                let mut vars = a.free_vars();
                vars.extend(b.free_vars());
                vars
            }
            TypeExpr::Forall(x, _, body) | TypeExpr::Exists(x, _, body) => {
                body.free_vars().into_iter().filter(|v| v != x).collect()
            }
            TypeExpr::Pi(x, a, b) | TypeExpr::Sigma(x, a, b) => {
                let mut vars = a.free_vars();
                vars.extend(b.free_vars().into_iter().filter(|v| v != x));
                vars
            }
            TypeExpr::Graded(_, inner) | TypeExpr::Effectful(inner, _) => inner.free_vars(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_universe_ordering() {
        assert!(Universe::Type0.leq(&Universe::Type1));
        assert!(Universe::Type1.leq(&Universe::TypeN(2)));
        assert!(!Universe::Type1.leq(&Universe::Type0));
    }

    #[test]
    fn test_kind_construction() {
        let functor_kind = Kind::type1();
        assert!(functor_kind.is_higher_kinded());
        assert!(!Kind::Star.is_higher_kinded());
    }

    #[test]
    fn test_type_expr_free_vars() {
        let ty = TypeExpr::forall(
            "a",
            Kind::Star,
            TypeExpr::arrow(TypeExpr::var("a"), TypeExpr::var("b")),
        );
        let fvs = ty.free_vars();
        assert_eq!(fvs, vec!["b".to_string()]);
    }
}
