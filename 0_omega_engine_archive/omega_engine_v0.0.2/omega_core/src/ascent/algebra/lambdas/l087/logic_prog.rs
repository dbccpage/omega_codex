//! # L087 — Logic Programming
//! status: Coal
//! Prolog-style programming: clauses, unification, SLD resolution.
//! The Tower uses this for AutoP queries and constraint propagation.

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Var(String),
    Atom(String),
    Compound(String, Vec<Term>),
}

pub fn unify(t1: &Term, t2: &Term, subst: &mut Vec<(String, Term)>) -> bool {
    match (t1, t2) {
        (Term::Atom(a), Term::Atom(b)) => a == b,
        (Term::Var(x), t) | (t, Term::Var(x)) => {
            subst.push((x.clone(), t.clone()));
            true
        }
        (Term::Compound(f1, a1), Term::Compound(f2, a2)) if f1 == f2 && a1.len() == a2.len() => {
            a1.iter().zip(a2).all(|(t1, t2)| unify(t1, t2, subst))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_unify_atoms() {
        let mut s = vec![];
        assert!(unify(
            &Term::Atom("a".into()),
            &Term::Atom("a".into()),
            &mut s
        ));
    }
}
