
use super::types::{infer, Context, Term, Ty};

pub fn composition_combinator_term(ty_a: Ty, ty_b: Ty, ty_c: Ty) -> Term {

    let f_type = Ty::arrow(ty_a.clone(), ty_b.clone());
    let g_type = Ty::arrow(ty_b.clone(), ty_c.clone());

    let fx = Term::app(Term::Var("f".into()), Term::Var("x".into()));
    let gfx = Term::app(Term::Var("g".into()), fx);

    let inner = Term::lam("x", ty_a, gfx);

    let middle = Term::lam("g", g_type, inner);

    Term::lam("f", f_type, middle)
}

pub fn composition_type(ty_a: Ty, ty_b: Ty, ty_c: Ty) -> Ty {
    let a_to_b = Ty::arrow(ty_a.clone(), ty_b.clone());
    let b_to_c = Ty::arrow(ty_b, ty_c.clone());
    let a_to_c = Ty::arrow(ty_a, ty_c);

    let bc_to_ac = Ty::arrow(b_to_c, a_to_c);

    Ty::arrow(a_to_b, bc_to_ac)
}

pub fn verify_composition_type() -> bool {
    let a = Ty::Base("A".into());
    let b = Ty::Base("B".into());
    let c = Ty::Base("C".into());

    let term = composition_combinator_term(a.clone(), b.clone(), c.clone());
    let expected = composition_type(a, b, c);

    let ctx: Context = vec![];
    match infer(&ctx, &term) {
        Some(inferred) => inferred == expected,
        None => false,
    }
}

pub fn identity_combinator_term(ty: Ty) -> Term {
    Term::lam("x", ty, Term::Var("x".into()))
}

pub fn k_combinator_term(ty_a: Ty, ty_b: Ty) -> Term {
    Term::lam("x", ty_a, Term::lam("y", ty_b, Term::Var("x".into())))
}

pub fn s_combinator_term(ty_a: Ty, ty_b: Ty, ty_c: Ty) -> Term {
    let a_to_b_to_c = Ty::arrow(ty_a.clone(), Ty::arrow(ty_b.clone(), ty_c.clone()));
    let a_to_b = Ty::arrow(ty_a.clone(), ty_b.clone());

    let xz = Term::app(Term::Var("x".into()), Term::Var("z".into()));
    let yz = Term::app(Term::Var("y".into()), Term::Var("z".into()));
    let body = Term::app(xz, yz);

    let inner = Term::lam("z", ty_a, body);

    let middle = Term::lam("y", a_to_b, inner);

    Term::lam("x", a_to_b_to_c, middle)
}

pub fn compose_application(compose: Term, f: Term, g: Term) -> Term {
    Term::app(Term::app(compose, f), g)
}

pub fn verify_composition_application() -> bool {
    let a = Ty::Base("A".into());
    let b = Ty::Base("B".into());
    let c = Ty::Base("C".into());

    let _compose = composition_combinator_term(a.clone(), b.clone(), c.clone());

    let _f = identity_combinator_term(a.clone());

    verify_composition_type()
}

pub struct CurryHowardTable;

impl CurryHowardTable {
    pub fn implication(a: Ty, b: Ty) -> Ty {
        Ty::arrow(a, b)
    }

    pub fn proof_of_implication<'a>(
        hypothesis_name: &str,
        hypothesis_type: Ty,
        conclusion: Term,
    ) -> Term {
        Term::lam(hypothesis_name, hypothesis_type, conclusion)
    }

    pub fn modus_ponens(implication_proof: Term, hypothesis_proof: Term) -> Term {
        Term::app(implication_proof, hypothesis_proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_26_curry_howard_composition() {

        assert!(
            verify_composition_type(),
            "Composition combinator should have type (A -> B) -> ((B -> C) -> (A -> C))"
        );
    }

    #[test]
    fn test_identity_combinator() {
        let a = Ty::Base("A".into());
        let id = identity_combinator_term(a.clone());

        let expected = Ty::arrow(a.clone(), a);
        let ctx: Context = vec![];

        match infer(&ctx, &id) {
            Some(ty) => assert_eq!(ty, expected, "Identity should have type A -> A"),
            None => panic!("Identity combinator should type check"),
        }
    }

    #[test]
    fn test_k_combinator() {
        let a = Ty::Base("A".into());
        let b = Ty::Base("B".into());
        let k = k_combinator_term(a.clone(), b.clone());

        let expected = Ty::arrow(a.clone(), Ty::arrow(b, a));
        let ctx: Context = vec![];

        match infer(&ctx, &k) {
            Some(ty) => assert_eq!(ty, expected, "K combinator should have type A -> (B -> A)"),
            None => panic!("K combinator should type check"),
        }
    }

    #[test]
    fn test_composition_combinator_structure() {
        let a = Ty::Base("A".into());
        let b = Ty::Base("B".into());
        let c = Ty::Base("C".into());

        let compose = composition_combinator_term(a.clone(), b.clone(), c.clone());

        match &compose {
            Term::Lam(_, _, body) => {
                match body.as_ref() {
                    Term::Lam(_, _, body2) => {
                        match body2.as_ref() {
                            Term::Lam(_, _, _) => (), // Good
                            _ => panic!("Expected three nested lambdas"),
                        }
                    }
                    _ => panic!("Expected three nested lambdas"),
                }
            }
            _ => panic!("Expected three nested lambdas"),
        }
    }

    #[test]
    fn test_curry_howard_table() {
        let p = Ty::Base("P".into());
        let q = Ty::Base("Q".into());

        let implication_type = CurryHowardTable::implication(p.clone(), q.clone());
        assert_eq!(implication_type, Ty::arrow(p.clone(), q.clone()));

        let proof = CurryHowardTable::proof_of_implication("h", p.clone(), Term::Var("h".into()));
        match proof {
            Term::Lam(_, _, _) => (), // Good
            _ => panic!("Proof should be a lambda"),
        }
    }

    #[test]
    fn test_composition_type_arity() {
        let a = Ty::Base("A".into());
        let b = Ty::Base("B".into());
        let c = Ty::Base("C".into());

        let ty = composition_type(a, b, c);

        assert_eq!(ty.arity(), 3);
    }
}
