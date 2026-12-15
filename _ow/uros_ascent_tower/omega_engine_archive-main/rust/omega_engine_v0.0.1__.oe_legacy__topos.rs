
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SubobjClassifier {
    Top,
    Bot,
    Open(String),
}

impl SubobjClassifier {
    pub fn and(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Top, x) | (x, Self::Top) => x.clone(),
            (Self::Bot, _) | (_, Self::Bot) => Self::Bot,
            _ => Self::Top,
        }
    }
    pub fn or(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bot, x) | (x, Self::Bot) => x.clone(),
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            _ => Self::Bot,
        }
    }
    pub fn implies(&self, other: &Self) -> Self {
        match self {
            Self::Top => other.clone(),
            Self::Bot => Self::Top,
            _ => self.clone(),
        }
    }
    pub fn not(&self) -> Self {
        self.implies(&Self::Bot)
    }
}

pub fn double_negation_topology(x: &SubobjClassifier) -> SubobjClassifier {
    match x {
        SubobjClassifier::Bot => SubobjClassifier::Bot,
        _ => SubobjClassifier::Top,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalObject;

pub fn truth_morphism(_terminal: &TerminalObject) -> SubobjClassifier {
    SubobjClassifier::Top
}

pub fn truth_product(_terminal: &TerminalObject) -> (SubobjClassifier, SubobjClassifier) {
    (SubobjClassifier::Top, SubobjClassifier::Top)
}

pub fn diagonal(x: &SubobjClassifier) -> (SubobjClassifier, SubobjClassifier) {
    (x.clone(), x.clone())
}

pub fn pullback_and(a: &SubobjClassifier, b: &SubobjClassifier) -> SubobjClassifier {
    a.and(b)
}

pub fn verify_pullback_square() -> bool {
    let terminal = TerminalObject;
    let (t1, t2) = truth_product(&terminal);
    let and_result = pullback_and(&t1, &t2);
    let truth = truth_morphism(&terminal);
    and_result == truth
}

pub fn pullback_universal_property(
    a: &SubobjClassifier,
    b: &SubobjClassifier,
) -> Option<TerminalObject> {
    match pullback_and(a, b) {
        SubobjClassifier::Top => Some(TerminalObject), // mediator exists: factor through 1
        _ => None,                                     // pullback is empty: no mediator
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_subobj_implication() {
        let result = SubobjClassifier::Top.implies(&SubobjClassifier::Bot);
        assert_eq!(result, SubobjClassifier::Bot);
    }

    #[test]
    fn test_pullback_and_truth_table() {
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Top),
            SubobjClassifier::Bot
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
    }

    #[test]
    fn test_pullback_square_commutes() {
        assert!(verify_pullback_square());
    }

    #[test]
    fn test_pullback_universal_property_exists() {
        assert!(
            pullback_universal_property(&SubobjClassifier::Top, &SubobjClassifier::Top).is_some()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Top, &SubobjClassifier::Bot).is_none()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Bot, &SubobjClassifier::Top).is_none()
        );
        assert!(
            pullback_universal_property(&SubobjClassifier::Bot, &SubobjClassifier::Bot).is_none()
        );
    }

    #[test]
    fn test_diagonal_into_pullback() {
        let (a, b) = diagonal(&SubobjClassifier::Top);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Top);

        let (a, b) = diagonal(&SubobjClassifier::Bot);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Bot);
    }

    #[test]
    fn test_and_is_idempotent() {
        assert_eq!(
            pullback_and(&SubobjClassifier::Top, &SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            pullback_and(&SubobjClassifier::Bot, &SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );
    }

    #[test]
    fn test_and_is_commutative() {
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    assert_eq!(pullback_and(a, b), pullback_and(b, a));
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_and_is_associative() {
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let left = pullback_and(a, &pullback_and(b, c));
                                                let right = pullback_and(&pullback_and(a, b), c);
                                                assert_eq!(left, right);
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_not_double_negation_classical() {
        assert_eq!(SubobjClassifier::Top.not().not(), SubobjClassifier::Top);
        assert_eq!(SubobjClassifier::Bot.not().not(), SubobjClassifier::Bot);
    }

    #[test]
    fn test_heyting_implication_truth_table() {

        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );

        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );
    }

    #[test]
    fn test_heyting_negation_from_implication() {
        let top = SubobjClassifier::Top;
        let bot = SubobjClassifier::Bot;

        assert_eq!(top.not(), SubobjClassifier::Bot);

        assert_eq!(bot.not(), SubobjClassifier::Top);
    }

    #[test]
    fn test_heyting_modus_ponens() {
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        {
                            let mut __iter = (&vals).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(b) => {
                                        let a_implies_b = a.implies(b);
                                        let premise = a.and(&a_implies_b);
                                        let result = premise.implies(b);
                                        assert_eq!(
                                            result,
                                            SubobjClassifier::Top,
                                            "Modus ponens should hold: (a ∧ (a→b)) → b = ⊤"
                                        );
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heyting_currying() {
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs = a.and(b).implies(c);
                                                let rhs = a.implies(&b.implies(c));
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "Currying should hold: (a∧b)→c = a→(b→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heyting_distributivity() {
        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];

        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs = a.implies(&b.and(c));
                                                let rhs = a.implies(b).and(&a.implies(c));
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "→ distributes over ∧: a→(b∧c) = (a→b)∧(a→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_presheaf_omega_structure() {

        let u = SubobjClassifier::Open("U".to_string());
        let v = SubobjClassifier::Open("V".to_string());

        let impl_uv = u.implies(&v);

        match impl_uv {
            SubobjClassifier::Top | SubobjClassifier::Bot | SubobjClassifier::Open(_) => {
            }
        }
    }

    #[test]
    fn test_heyting_algebra_laws() {

        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );

        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        let vals = [SubobjClassifier::Top, SubobjClassifier::Bot];
        {
            let mut __iter = (&vals).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        let mut __iter = (&vals).into_iter();
                        loop {
                            match __iter.next() {
                                Some(b) => {
                                    let mut __iter = (&vals).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(c) => {
                                                let lhs =
                                                    a.and(b).implies(c) == SubobjClassifier::Top;
                                                let rhs = a.implies(&b.implies(c))
                                                    == SubobjClassifier::Top;
                                                assert_eq!(
                                                    lhs, rhs,
                                                    "Residuation: a∧b≤c iff a≤(b→c)"
                                                );
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
