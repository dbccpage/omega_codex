
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sentence {
    pub content: String,
    pub is_self_referential: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TruthValue {
    True,
    False,
}

#[derive(Debug, Clone)]
pub struct TruthPredicate {
    pub assignments: Vec<(Sentence, TruthValue)>,
}

#[derive(Debug, Clone)]
pub struct UndefinabilityVerdict {
    pub liar_sentence_exists: bool,
    pub is_consistent: bool,
    pub liar: Option<Sentence>,
    pub h1_obstruction: f64,
}

pub fn check_undefinability(predicate: &TruthPredicate) -> UndefinabilityVerdict {
    let liar: Option<&(Sentence, TruthValue)> = predicate
        .assignments
        .iter()
        .find(|(s, _)| s.is_self_referential);

    match liar {
        Some((sentence, _value)) => {
            UndefinabilityVerdict {
                liar_sentence_exists: true,
                is_consistent: false,
                liar: Some(sentence.clone()),
                h1_obstruction: 1.0,
            }
        }
        None => {
            UndefinabilityVerdict {
                liar_sentence_exists: false,
                is_consistent: true,
                liar: None,
                h1_obstruction: 0.0,
            }
        }
    }
}

pub fn is_tarski_sufficient(has_quotation: bool, has_truth_symbol: bool) -> bool {
    has_quotation && has_truth_symbol
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_liar_produces_inconsistency() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "this sentence is false".into(),
                        is_self_referential: true,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(v.liar_sentence_exists, "Liar sentence exists");
        assert!(
            !v.is_consistent,
            "Truth predicate is inconsistent with Liar"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: self-reference obstruction");
    }

    #[test]
    fn test_restricted_fragment_consistent() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "grass is green".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(!v.liar_sentence_exists);
        assert!(v.is_consistent, "No self-reference → consistent fragment");
    }

    #[test]
    fn test_tarski_sufficiency() {
        assert!(
            is_tarski_sufficient(true, true),
            "Language with quotation + truth symbol is Tarski-sufficient"
        );
        assert!(
            !is_tarski_sufficient(true, false),
            "Without truth symbol, cannot form Liar"
        );
    }
}
