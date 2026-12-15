
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum IplFormula {
    Atom(String),
    Top,                                       // ⊤
    Bottom,                                    // ⊥
    And(Box<IplFormula>, Box<IplFormula>),     // ∧
    Or(Box<IplFormula>, Box<IplFormula>),      // ∨
    Implies(Box<IplFormula>, Box<IplFormula>), // →
    Not(Box<IplFormula>),                      // ¬ (sugar for → ⊥)
}

impl IplFormula {
    pub fn desugar(self) -> Self {
        match self {
            IplFormula::Not(f) => IplFormula::Implies(f, Box::new(IplFormula::Bottom)),
            IplFormula::And(a, b) => IplFormula::And(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Or(a, b) => IplFormula::Or(Box::new(a.desugar()), Box::new(b.desugar())),
            IplFormula::Implies(a, b) => {
                IplFormula::Implies(Box::new(a.desugar()), Box::new(b.desugar()))
            }
            other => other,
        }
    }

    pub fn complexity(&self) -> usize {
        match self {
            IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => 0,
            IplFormula::Not(f) => 1 + f.complexity(),
            IplFormula::And(a, b) | IplFormula::Or(a, b) | IplFormula::Implies(a, b) => {
                1 + a.complexity() + b.complexity()
            }
        }
    }

    pub fn is_classical_only(&self) -> bool {
        match self {
            IplFormula::Or(a, b) => {
                matches!(b.as_ref(), IplFormula::Not(c) if c.as_ref() == a.as_ref())
            }
            IplFormula::Implies(a, b) => {
                if let IplFormula::Not(inner) = a.as_ref() {
                    if let IplFormula::Not(c) = inner.as_ref() {
                        return c.as_ref() == b.as_ref();
                    }
                }
                false
            }
            _ => false,
        }
    }
}

pub fn double_negation_translate(f: &IplFormula) -> IplFormula {
    match f {
        IplFormula::Atom(_) | IplFormula::Top | IplFormula::Bottom => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(f.clone()))))
        }
        IplFormula::And(a, b) => IplFormula::And(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Or(a, b) => {
            IplFormula::Not(Box::new(IplFormula::Not(Box::new(IplFormula::Or(
                Box::new(double_negation_translate(a)),
                Box::new(double_negation_translate(b)),
            )))))
        }
        IplFormula::Implies(a, b) => IplFormula::Implies(
            Box::new(double_negation_translate(a)),
            Box::new(double_negation_translate(b)),
        ),
        IplFormula::Not(a) => IplFormula::Not(Box::new(double_negation_translate(a))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_excluded_middle_is_classical_only() {
        let p = IplFormula::Atom("p".into());
        let em = IplFormula::Or(Box::new(p.clone()), Box::new(IplFormula::Not(Box::new(p))));
        assert!(em.is_classical_only());
    }

    #[test]
    fn test_desugar_negation() {
        let not_p = IplFormula::Not(Box::new(IplFormula::Atom("p".into())));
        let desugared = not_p.desugar();
        assert!(matches!(desugared, IplFormula::Implies(_, b) if *b == IplFormula::Bottom));
    }

    #[test]
    fn test_complexity() {
        let f = IplFormula::Implies(
            Box::new(IplFormula::Atom("p".into())),
            Box::new(IplFormula::Atom("q".into())),
        );
        assert_eq!(f.complexity(), 1);
    }
}
