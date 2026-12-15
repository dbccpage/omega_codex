// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l087__logic_prog.rs bytes=1076 sha256=0fac04ad1ad38cb922170269897c452faf86f2262eeb491d22db98c46cb0fd4f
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l087__logic_prog.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__logic_prog.rs bytes=884 sha256=f30cb6e5b81e0f743b8b1f61c073503f2cb5819a374475f61881dee9c9ff4bfd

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__logic_prog.rs
