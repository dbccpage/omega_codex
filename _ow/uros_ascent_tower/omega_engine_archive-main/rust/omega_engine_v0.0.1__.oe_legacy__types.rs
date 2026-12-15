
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
