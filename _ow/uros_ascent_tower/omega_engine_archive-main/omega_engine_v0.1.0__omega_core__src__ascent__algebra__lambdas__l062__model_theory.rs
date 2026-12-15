//! # L062 — Model Theory
//! status: Coal
//! A model M of a theory T satisfies all axioms of T. Syntax ↔ Semantics.
//! Completeness theorem (Gödel): if T is consistent, it has a model.
//! Wittgenstein's limit (L291): "whereof one cannot speak, thereof one must be silent."
//! Tower: down → l020 (set theory, logic), up → l163 (Ruliad = all computations)

#[derive(Debug, Clone, PartialEq)]
pub enum Formula {
    Atom(String),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    ForAll(String, Box<Formula>),
}

impl Formula {
    pub fn eval(&self, model: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Formula::Atom(a) => model(a),
            Formula::Not(p) => !p.eval(model),
            Formula::And(p, q) => p.eval(model) && q.eval(model),
            Formula::Or(p, q) => p.eval(model) || q.eval(model),
            Formula::Implies(p, q) => !p.eval(model) || q.eval(model),
            Formula::ForAll(_, f) => f.eval(model), // simplified: universal over model
        }
    }
}

/// Tautology: formula true in all models.
pub fn is_propositional_tautology(f: &Formula, atoms: &[&str]) -> bool {
    let n = atoms.len();
    {
        let mut __iter = (0..(1u64 << n)).into_iter();
        loop {
            match __iter.next() {
                Some(mask) => {
                    let model = |a: &str| {
                        atoms
                            .iter()
                            .position(|&x| x == a)
                            .map(|i| (mask >> i) & 1 == 1)
                            .unwrap_or(false)
                    };
                    if !f.eval(&model) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_excluded_middle() {
        // P ∨ ¬P is a tautology
        let em = Formula::Or(
            Box::new(Formula::Atom("P".into())),
            Box::new(Formula::Not(Box::new(Formula::Atom("P".into())))),
        );
        assert!(is_propositional_tautology(&em, &["P"]));
    }
}
