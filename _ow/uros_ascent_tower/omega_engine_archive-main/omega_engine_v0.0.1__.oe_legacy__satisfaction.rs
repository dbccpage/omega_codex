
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
