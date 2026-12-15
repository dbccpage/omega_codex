// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l046__types.rs bytes=2450 sha256=8827b7501106927557b9f9f8f08a4c1ed6fa0d83b3b3fa50d0611e82a5c5763b
//! # L046 — Type Theory
//! status: Coal
//! Simple type theory: types as propositions (Curry-Howard), λ-terms, β-reduction.
//! Foundation for the Anomalon compiler's type checker.
//! Tower: down → l020 (logic), up → l047 (dependent types), l161 (HoTT)

/// A simple type: base type or function type.
#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Base(String),
    Fn(Box<Ty>, Box<Ty>),
}

impl Ty {
    pub fn arrow(a: Ty, b: Ty) -> Self {
        Ty::Fn(Box::new(a), Box::new(b))
    }
    pub fn is_base(&self) -> bool {
        matches!(self, Ty::Base(_))
    }
    /// Arity: how many arguments before reaching base type.
    pub fn arity(&self) -> usize {
        match self {
            Ty::Base(_) => 0,
            Ty::Fn(_, b) => 1 + b.arity(),
        }
    }
}

/// Type context: variable → type assignments.
pub type Context = Vec<(String, Ty)>;

pub fn lookup<'a>(ctx: &'a Context, var: &str) -> Option<&'a Ty> {
    ctx.iter().rev().find(|(v, _)| v == var).map(|(_, t)| t)
}

/// A λ-term.
#[derive(Debug, Clone)]
pub enum Term {
    Var(String),
    Lam(String, Ty, Box<Term>),
    App(Box<Term>, Box<Term>),
}

impl Term {
    pub fn lam(x: &str, ty: Ty, body: Term) -> Self {
        Term::Lam(x.to_string(), ty, Box::new(body))
    }
    pub fn app(f: Term, a: Term) -> Self {
        Term::App(Box::new(f), Box::new(a))
    }
}

/// Type inference (simple type theory, no polymorphism).
pub fn infer(ctx: &Context, term: &Term) -> Option<Ty> {
    match term {
        Term::Var(x) => lookup(ctx, x).cloned(),
        Term::Lam(x, ty, body) => {
            let mut ctx2 = ctx.clone();
            ctx2.push((x.clone(), ty.clone()));
            let body_ty = infer(&ctx2, body)?;
            Some(Ty::arrow(ty.clone(), body_ty))
        }
        Term::App(f, a) => {
            let f_ty = infer(ctx, f)?;
            let a_ty = infer(ctx, a)?;
            match f_ty {
                Ty::Fn(dom, cod) if *dom == a_ty => Some(*cod),
                _ => None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_identity_type() {
        // λ(x:A). x : A → A
        let a = Ty::Base("A".into());
        let id = Term::lam("x", a.clone(), Term::Var("x".into()));
        let ty = infer(&vec![], &id).unwrap();
        assert_eq!(ty, Ty::arrow(a.clone(), a));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l046__types.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__types.rs bytes=1913 sha256=ea440a9793dbf93c5634d3e7d38187f29b2c28cb58518df94f92d61685e841af

#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Base(String),
    Fn(Box<Ty>, Box<Ty>),
}

impl Ty {
    pub fn arrow(a: Ty, b: Ty) -> Self {
        Ty::Fn(Box::new(a), Box::new(b))
    }
    pub fn is_base(&self) -> bool {
        matches!(self, Ty::Base(_))
    }
    pub fn arity(&self) -> usize {
        match self {
            Ty::Base(_) => 0,
            Ty::Fn(_, b) => 1 + b.arity(),
        }
    }
}

pub type Context = Vec<(String, Ty)>;

pub fn lookup<'a>(ctx: &'a Context, var: &str) -> Option<&'a Ty> {
    ctx.iter().rev().find(|(v, _)| v == var).map(|(_, t)| t)
}

#[derive(Debug, Clone)]
pub enum Term {
    Var(String),
    Lam(String, Ty, Box<Term>),
    App(Box<Term>, Box<Term>),
}

impl Term {
    pub fn lam(x: &str, ty: Ty, body: Term) -> Self {
        Term::Lam(x.to_string(), ty, Box::new(body))
    }
    pub fn app(f: Term, a: Term) -> Self {
        Term::App(Box::new(f), Box::new(a))
    }
}

pub fn infer(ctx: &Context, term: &Term) -> Option<Ty> {
    match term {
        Term::Var(x) => lookup(ctx, x).cloned(),
        Term::Lam(x, ty, body) => {
            let mut ctx2 = ctx.clone();
            ctx2.push((x.clone(), ty.clone()));
            let body_ty = infer(&ctx2, body)?;
            Some(Ty::arrow(ty.clone(), body_ty))
        }
        Term::App(f, a) => {
            let f_ty = infer(ctx, f)?;
            let a_ty = infer(ctx, a)?;
            match f_ty {
                Ty::Fn(dom, cod) if *dom == a_ty => Some(*cod),
                _ => None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_identity_type() {
        let a = Ty::Base("A".into());
        let id = Term::lam("x", a.clone(), Term::Var("x".into()));
        let ty = infer(&vec![], &id).unwrap();
        assert_eq!(ty, Ty::arrow(a.clone(), a));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__types.rs
