
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Universe {
    Type0,
    Type1,
    TypeN(u32),
    Omega,
}

impl Universe {
    pub fn succ(&self) -> Universe {
        match self {
            Universe::Type0 => Universe::Type1,
            Universe::Type1 => Universe::TypeN(2),
            Universe::TypeN(n) => Universe::TypeN(n + 1),
            Universe::Omega => Universe::Omega,
        }
    }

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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    Star,
    Arrow(Box<Kind>, Box<Kind>),
    Constraint,
    Row,
    Indexed(Universe),
}

impl Kind {
    pub fn arrow(from: Kind, to: Kind) -> Kind {
        Kind::Arrow(Box::new(from), Box::new(to))
    }

    pub fn type1() -> Kind {
        Kind::arrow(Kind::Star, Kind::Star)
    }

    pub fn type2() -> Kind {
        Kind::arrow(Kind::Star, Kind::arrow(Kind::Star, Kind::Star))
    }

    pub fn is_higher_kinded(&self) -> bool {
        matches!(self, Kind::Arrow(_, _))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeExpr {
    Var(String),

    Con(String, Kind),

    App(Box<TypeExpr>, Box<TypeExpr>),

    Arrow(Box<TypeExpr>, Box<TypeExpr>),

    Forall(String, Kind, Box<TypeExpr>),

    Exists(String, Kind, Box<TypeExpr>),

    Product(Box<TypeExpr>, Box<TypeExpr>),

    Sum(Box<TypeExpr>, Box<TypeExpr>),

    Unit,

    Void,

    Pi(String, Box<TypeExpr>, Box<TypeExpr>),

    Sigma(String, Box<TypeExpr>, Box<TypeExpr>),

    Graded(
        Box<crate::ascent::lambdas::l098::graded_modal::Grade>,
        Box<TypeExpr>,
    ),

    Effectful(
        Box<TypeExpr>,
        Box<crate::ascent::lambdas::l098::effect_system::EffectRow>,
    ),
}

impl TypeExpr {
    pub fn var(name: &str) -> TypeExpr {
        TypeExpr::Var(name.to_string())
    }

    pub fn con(name: &str, kind: Kind) -> TypeExpr {
        TypeExpr::Con(name.to_string(), kind)
    }

    pub fn arrow(from: TypeExpr, to: TypeExpr) -> TypeExpr {
        TypeExpr::Arrow(Box::new(from), Box::new(to))
    }

    pub fn app(f: TypeExpr, x: TypeExpr) -> TypeExpr {
        TypeExpr::App(Box::new(f), Box::new(x))
    }

    pub fn forall(var: &str, kind: Kind, body: TypeExpr) -> TypeExpr {
        TypeExpr::Forall(var.to_string(), kind, Box::new(body))
    }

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
