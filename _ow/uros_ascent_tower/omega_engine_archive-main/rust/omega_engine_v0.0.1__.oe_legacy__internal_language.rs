
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InternalType {
    pub name: String,
    pub homotopy_level: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    pub context: InternalType,
    pub target_type: InternalType,
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proposition {
    pub context: InternalType,
    pub content: String,
}

#[derive(Debug, Clone)]
pub struct SubobjectClassifier {
    pub is_boolean: bool,
    pub operations: Vec<LogicalOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogicalOperation {
    Conjunction,           // ∧ : Ω × Ω → Ω
    Disjunction,           // ∨ : Ω × Ω → Ω
    Implication,           // ⇒ : Ω × Ω → Ω
    Negation,              // ¬ : Ω → Ω
    UniversalQuantifier,   // ∀ : Ω^A → Ω (for each type A)
    ExistentialQuantifier, // ∃ : Ω^A → Ω
}

#[derive(Debug, Clone)]
pub struct InternalLanguage {
    pub types: Vec<InternalType>,
    pub terms: Vec<Term>,
    pub propositions: Vec<Proposition>,
    pub omega: SubobjectClassifier,
}

#[derive(Debug, Clone)]
pub struct LanguageVerdict {
    pub has_omega: bool,
    pub is_boolean: bool,
    pub is_intuitionistic: bool,
    pub type_count: usize,
    pub term_count: usize,
    pub godel_obstruction: f64,
    pub universe_homotopy_level: Option<i64>,
}

pub fn construct_internal_language(
    types: Vec<InternalType>,
    terms: Vec<Term>,
    propositions: Vec<Proposition>,
    is_boolean: bool,
) -> InternalLanguage {
    let operations = vec![
        LogicalOperation::Conjunction,
        LogicalOperation::Disjunction,
        LogicalOperation::Implication,
        LogicalOperation::Negation,
        LogicalOperation::UniversalQuantifier,
        LogicalOperation::ExistentialQuantifier,
    ];

    InternalLanguage {
        types,
        terms,
        propositions,
        omega: SubobjectClassifier {
            is_boolean,
            operations,
        },
    }
}

pub fn verify_language(lang: &InternalLanguage) -> LanguageVerdict {
    let has_omega = !lang.omega.operations.is_empty();

    let universe_level = lang
        .types
        .iter()
        .filter(|t| t.name.contains("Universe") || t.name.contains("U"))
        .map(|t| t.homotopy_level)
        .max();

    let self_ref_count = lang
        .terms
        .iter()
        .filter(|t| t.context == t.target_type)
        .count();

    LanguageVerdict {
        has_omega,
        is_boolean: lang.omega.is_boolean,
        is_intuitionistic: !lang.omega.is_boolean,
        type_count: lang.types.len(),
        term_count: lang.terms.len(),
        godel_obstruction: match self_ref_count > 0 {
            true => 1.0,
            false => 0.0,
        },
        universe_homotopy_level: universe_level,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Judgment {
    pub context: InternalType,
    pub term: String,
    pub type_annotation: InternalType,
}

pub fn check_curry_howard(
    judgment: &Judgment,
    available_morphisms: &[(InternalType, InternalType)],
) -> CurryHowardVerdict {
    let proof_exists = available_morphisms
        .iter()
        .any(|(from, to)| *from == judgment.context && *to == judgment.type_annotation);

    CurryHowardVerdict {
        judgment: judgment.clone(),
        morphism_exists: proof_exists,
        is_inhabited: proof_exists,
    }
}

#[derive(Debug, Clone)]
pub struct CurryHowardVerdict {
    pub judgment: Judgment,
    pub morphism_exists: bool,
    pub is_inhabited: bool,
}

pub fn check_univalence(
    type_a: &InternalType,
    type_b: &InternalType,
    equivalences_exist: bool,
) -> UnivalenceVerdict {
    let are_equal = type_a == type_b;

    UnivalenceVerdict {
        types_equal: are_equal,
        equivalence_exists: equivalences_exist,
        univalence_holds: are_equal == equivalences_exist,
    }
}

#[derive(Debug, Clone)]
pub struct UnivalenceVerdict {
    pub types_equal: bool,
    pub equivalence_exists: bool,
    pub univalence_holds: bool,
}

#[derive(Debug, Clone)]
pub struct ToposSentence {
    pub name: String,
    pub proposition: Proposition,
    pub truth_value: Option<bool>,
}

#[derive(Debug, Clone)]
pub struct MorphismChain {
    pub steps: Vec<Term>,
}

impl MorphismChain {
    pub fn is_composable(&self) -> bool {
        self.steps
            .windows(2)
            .all(|pair| pair[0].target_type == pair[1].context)
    }

    pub fn domain(&self) -> Option<&InternalType> {
        self.steps.first().map(|t| &t.context)
    }

    pub fn codomain(&self) -> Option<&InternalType> {
        self.steps.last().map(|t| &t.target_type)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_types() -> Vec<InternalType> {
        vec![
            InternalType {
                name: "Nat".into(),
                homotopy_level: 0,
            },
            InternalType {
                name: "Bool".into(),
                homotopy_level: -1,
            },
            InternalType {
                name: "Universe".into(),
                homotopy_level: 1,
            },
        ]
    }

    fn sample_terms() -> Vec<Term> {
        let nat = InternalType {
            name: "Nat".into(),
            homotopy_level: 0,
        };
        let bool_t = InternalType {
            name: "Bool".into(),
            homotopy_level: -1,
        };
        vec![
            Term {
                context: nat.clone(),
                target_type: bool_t.clone(),
                name: "is_even".into(),
            },
            Term {
                context: nat.clone(),
                target_type: nat.clone(),
                name: "succ".into(),
            },
        ]
    }

    #[test]
    fn test_internal_language_construction() {
        let lang = construct_internal_language(sample_types(), sample_terms(), vec![], false);
        let v = verify_language(&lang);
        assert!(v.has_omega, "Language has subobject classifier");
        assert!(
            v.is_intuitionistic,
            "Non-Boolean topos → intuitionistic logic"
        );
        assert!(!v.is_boolean, "Not Boolean");
        assert_eq!(v.type_count, 3);
        assert_eq!(v.term_count, 2);
    }

    #[test]
    fn test_boolean_topos() {
        let lang = construct_internal_language(sample_types(), vec![], vec![], true);
        let v = verify_language(&lang);
        assert!(v.is_boolean, "Boolean topos → classical logic");
    }

    #[test]
    fn test_self_reference_obstruction() {
        let nat = InternalType {
            name: "Nat".into(),
            homotopy_level: 0,
        };
        let self_ref = Term {
            context: nat.clone(),
            target_type: nat.clone(),
            name: "self_apply".into(),
        };
        let lang = construct_internal_language(vec![nat], vec![self_ref], vec![], false);
        let v = verify_language(&lang);
        assert!(
            v.godel_obstruction > 0.0,
            "Self-referential term → Gödel obstruction"
        );
    }

    #[test]
    fn test_curry_howard_proof_exists() {
        let nat = InternalType {
            name: "Nat".into(),
            homotopy_level: 0,
        };
        let bool_t = InternalType {
            name: "Bool".into(),
            homotopy_level: -1,
        };
        let judgment = Judgment {
            context: nat.clone(),
            term: "is_even".into(),
            type_annotation: bool_t.clone(),
        };
        let morphisms = vec![(nat.clone(), bool_t.clone())];
        let v = check_curry_howard(&judgment, &morphisms);
        assert!(
            v.morphism_exists,
            "Morphism Nat → Bool exists → judgment derivable"
        );
        assert!(v.is_inhabited, "Type is inhabited");
    }

    #[test]
    fn test_univalence() {
        let a = InternalType {
            name: "A".into(),
            homotopy_level: 0,
        };
        let b = InternalType {
            name: "A".into(),
            homotopy_level: 0,
        };
        let v = check_univalence(&a, &b, true);
        assert!(
            v.univalence_holds,
            "Equal types with equivalence → univalence holds"
        );
    }

    #[test]
    fn test_univalence_failure() {
        let a = InternalType {
            name: "A".into(),
            homotopy_level: 0,
        };
        let b = InternalType {
            name: "B".into(),
            homotopy_level: 0,
        };
        let v = check_univalence(&a, &b, true);
        assert!(
            !v.univalence_holds,
            "Unequal types with equivalence → univalence violated (need to identify)"
        );
    }

    #[test]
    fn test_morphism_chain_composable() {
        let nat = InternalType {
            name: "Nat".into(),
            homotopy_level: 0,
        };
        let bool_t = InternalType {
            name: "Bool".into(),
            homotopy_level: -1,
        };
        let chain = MorphismChain {
            steps: vec![
                Term {
                    context: nat.clone(),
                    target_type: nat.clone(),
                    name: "succ".into(),
                },
                Term {
                    context: nat.clone(),
                    target_type: bool_t.clone(),
                    name: "is_even".into(),
                },
            ],
        };
        assert!(chain.is_composable(), "succ then is_even is composable");
    }

    #[test]
    fn test_morphism_chain_not_composable() {
        let nat = InternalType {
            name: "Nat".into(),
            homotopy_level: 0,
        };
        let bool_t = InternalType {
            name: "Bool".into(),
            homotopy_level: -1,
        };
        let chain = MorphismChain {
            steps: vec![
                Term {
                    context: nat.clone(),
                    target_type: bool_t.clone(),
                    name: "is_even".into(),
                },
                Term {
                    context: nat.clone(),
                    target_type: nat.clone(),
                    name: "succ".into(),
                },
            ],
        };
        assert!(
            !chain.is_composable(),
            "is_even:Nat→Bool then succ:Nat→Nat is NOT composable (Bool ≠ Nat)"
        );
    }

    #[test]
    fn test_universe_homotopy_level() {
        let lang = construct_internal_language(sample_types(), vec![], vec![], false);
        let v = verify_language(&lang);
        assert_eq!(
            v.universe_homotopy_level,
            Some(1),
            "Universe type has homotopy level 1 (groupoid)"
        );
    }
}
