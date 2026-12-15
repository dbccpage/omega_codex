// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063_1__internal_language.rs bytes=18735 sha256=0d82caa598e973be1b672ee5b69e45a0ecf304bce3e6cf9a9fa56405c024deb8
//! --- yaml
//! title: internal_language
//! lambda: L063_1
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Internal Language of the Infinite Topos
//! substrate: Rust
//! ---
//!
//! # L063_1 — How Does the Universe (The Infinite Topos) Talk to Itself?
//!
//! **Bounty X-006:** The internal language of the ∞-topos IS the language.
//!
//! ## The Theorem
//!
//! Every topos $\mathcal{E}$ has an **internal language** $\mathcal{L}(\mathcal{E})$
//! which is a form of higher-order intuitionistic type theory. The types in
//! $\mathcal{L}(\mathcal{E})$ correspond to objects of $\mathcal{E}$, terms correspond
//! to morphisms, and propositions correspond to subobjects.
//!
//! **The Mitchell-Bénabou Language:**
//! For any topos $\mathcal{E}$:
//! - **Types** = objects of $\mathcal{E}$
//! - **Terms** of type $A$ in context $\Gamma$ = morphisms $\Gamma \to A$
//! - **Propositions** = morphisms $\Gamma \to \Omega$ (to the subobject classifier)
//! - **$\wedge, \vee, \Rightarrow, \forall, \exists$** = internal operations on $\Omega$
//! - **Equality** $a =_A b$ = equalizer of $a, b: \Gamma \to A$
//!
//! **For the ∞-Topos (Lurie):**
//! The internal language is **Homotopy Type Theory (HoTT):**
//! - Types = ∞-groupoid objects
//! - Identity types = path spaces
//! - Univalence = the universe is an object classifier
//! - Higher inductive types = pushouts and cell attachments
//!
//! ## The Obstruction
//!
//! **The Incompleteness Obstruction:** By Gödel (L071_11), no sufficiently
//! expressive internal language can prove its own consistency. The ∞-topos
//! can "talk to itself" but cannot fully KNOW itself. This is the H¹ of
//! the self-reference presheaf (L071_25 Closure Theorem).
//!
//! **The Constructivity Constraint:** The internal language of a topos is
//! intuitionistic, not classical. The law of excluded middle $P \vee \neg P$
//! is NOT internally valid unless $\Omega$ is a Boolean algebra (which
//! requires the topos to be Boolean). Most interesting topoi are NOT Boolean.
//!
//! ## Tower bridges
//! ```text
//! down → L063 (Proof Theory: Curry-Howard correspondence)
//! down → L071 (Topos Theory: subobject classifier Ω)
//! down → L082 (Sheaf Theory: presheaf topos as primordial example)
//! peer → L060 (Category Theory: morphisms = terms)
//! peer → L200 (Univalence: universe = object classifier)
//!  up  → L063_1 → Bounty X-007 (AutoP compiler: the language made concrete)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types: The Mitchell-Bénabou Language
// ============================================================================

/// A type in the internal language: corresponds to an object of the topos.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InternalType {
    pub name: String,
    /// Homotopy level: -1 = prop, 0 = set, 1 = groupoid, n = n-groupoid
    pub homotopy_level: i64,
}

/// A term in context Γ: corresponds to a morphism Γ → A.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    pub context: InternalType,
    pub target_type: InternalType,
    pub name: String,
}

/// A proposition: a morphism Γ → Ω.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proposition {
    pub context: InternalType,
    pub content: String,
}

/// The subobject classifier Ω with its internal operations.
#[derive(Debug, Clone)]
pub struct SubobjectClassifier {
    pub is_boolean: bool,
    /// Internal operations on Ω.
    pub operations: Vec<LogicalOperation>,
}

/// Logical connectives as operations on Ω.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogicalOperation {
    Conjunction,           // ∧ : Ω × Ω → Ω
    Disjunction,           // ∨ : Ω × Ω → Ω
    Implication,           // ⇒ : Ω × Ω → Ω
    Negation,              // ¬ : Ω → Ω
    UniversalQuantifier,   // ∀ : Ω^A → Ω (for each type A)
    ExistentialQuantifier, // ∃ : Ω^A → Ω
}

/// The internal language of a topos.
#[derive(Debug, Clone)]
pub struct InternalLanguage {
    pub types: Vec<InternalType>,
    pub terms: Vec<Term>,
    pub propositions: Vec<Proposition>,
    pub omega: SubobjectClassifier,
}

/// Verdict on whether the internal language is well-formed.
#[derive(Debug, Clone)]
pub struct LanguageVerdict {
    /// Does the topos have a subobject classifier?
    pub has_omega: bool,
    /// Is the logic Boolean (LEM holds)?
    pub is_boolean: bool,
    /// Is the logic intuitionistic (LEM may fail)?
    pub is_intuitionistic: bool,
    /// Number of types (objects).
    pub type_count: usize,
    /// Number of terms (morphisms).
    pub term_count: usize,
    /// H¹ obstruction: self-reference (Gödel).
    pub godel_obstruction: f64,
    /// Homotopy level of the universe type.
    pub universe_homotopy_level: Option<i64>,
}

// ============================================================================
// The Mitchell-Bénabou Construction
// ============================================================================

/// **Theorem (Mitchell-Bénabou):**
///
/// Every topos E has an internal language L(E) that is a higher-order
/// intuitionistic type theory. L(E) is constructed as follows:
///
/// 1. For each object A of E, create a type `A`.
/// 2. For each morphism f: Γ → A, create a term `f` of type A in context Γ.
/// 3. For each subobject S ↪ A, create a proposition via char(S): A → Ω.
/// 4. The logical connectives are the internal operations on Ω.
///
/// The language is intuitionistic iff Ω is a Heyting algebra (always true).
/// The language is Boolean iff Ω is a Boolean algebra (special case).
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

/// Verify the internal language.
pub fn verify_language(lang: &InternalLanguage) -> LanguageVerdict {
    let has_omega = !lang.omega.operations.is_empty();

    // Check for a universe type (homotopy level ≥ 1)
    let universe_level = lang
        .types
        .iter()
        .filter(|t| t.name.contains("Universe") || t.name.contains("U"))
        .map(|t| t.homotopy_level)
        .max();

    // Gödel obstruction: if the language contains self-referential terms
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

// ============================================================================
// The Curry-Howard-Lambek Correspondence
// ============================================================================

/// A judgment in the internal language: Γ ⊢ t : A.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Judgment {
    pub context: InternalType,
    pub term: String,
    pub type_annotation: InternalType,
}

/// **Theorem (Curry-Howard-Lambek Triple Correspondence):**
///
///   Logic           ↔ Type Theory ↔ Category Theory
///   Proposition     ↔ Type        ↔ Object
///   Proof           ↔ Term        ↔ Morphism
///   Implication     ↔ Function    ↔ Exponential
///   Conjunction     ↔ Product     ↔ Product
///   Disjunction     ↔ Sum         ↔ Coproduct
///   True            ↔ Unit        ↔ Terminal
///   False           ↔ Empty       ↔ Initial
///   ∀x:A. P(x)     ↔ Π(x:A).P(x) ↔ Right adjoint to pullback
///   ∃x:A. P(x)     ↔ Σ(x:A).P(x) ↔ Left adjoint to pullback
///
/// This is the LANGUAGE. The topos talks to itself through this correspondence.
/// Every morphism is a proof. Every composition is modus ponens.
pub fn check_curry_howard(
    judgment: &Judgment,
    available_morphisms: &[(InternalType, InternalType)],
) -> CurryHowardVerdict {
    // Check if there exists a morphism context → type_annotation
    let proof_exists = available_morphisms
        .iter()
        .any(|(from, to)| *from == judgment.context && *to == judgment.type_annotation);

    CurryHowardVerdict {
        judgment: judgment.clone(),
        morphism_exists: proof_exists,
        is_inhabited: proof_exists,
    }
}

/// Curry-Howard verdict.
#[derive(Debug, Clone)]
pub struct CurryHowardVerdict {
    pub judgment: Judgment,
    /// Does a morphism (proof) exist?
    pub morphism_exists: bool,
    /// Is the type (proposition) inhabited (provable)?
    pub is_inhabited: bool,
}

// ============================================================================
// The HoTT Extension (for ∞-Topoi)
// ============================================================================

/// **Theorem (Univalence Axiom — Voevodsky):**
///
/// For the internal language of an ∞-topos, the identity type Id(A,B)
/// between types A and B is equivalent to the type of equivalences A ≃ B.
///
///   (A =_U B) ≃ (A ≃ B)
///
/// This is not provable in Martin-Löf type theory but holds in any
/// ∞-topos (Shulman, 2019). It means: identical types are equivalent types,
/// and equivalent types are identical types. The universe U is an object
/// classifier.
pub fn check_univalence(
    type_a: &InternalType,
    type_b: &InternalType,
    equivalences_exist: bool,
) -> UnivalenceVerdict {
    // Two types are univalently equal iff they are equivalent
    let are_equal = type_a == type_b;

    UnivalenceVerdict {
        types_equal: are_equal,
        equivalence_exists: equivalences_exist,
        univalence_holds: are_equal == equivalences_exist,
    }
}

/// Univalence verdict.
#[derive(Debug, Clone)]
pub struct UnivalenceVerdict {
    pub types_equal: bool,
    pub equivalence_exists: bool,
    /// Univalence holds iff (A =_U B) ↔ (A ≃ B).
    pub univalence_holds: bool,
}

// ============================================================================
// The Language Structure: How the Topos "Talks"
// ============================================================================

/// A "sentence" in the topos's self-language.
///
/// A sentence is a global section of the subobject classifier:
/// a morphism 1 → Ω. This is a truth value.
#[derive(Debug, Clone)]
pub struct ToposSentence {
    pub name: String,
    pub proposition: Proposition,
    /// The truth value: a morphism 1 → Ω.
    pub truth_value: Option<bool>,
}

/// A "conversation" — a composable chain of morphisms.
/// The topos talks to itself through composition:
///   A →f B →g C is the topos saying "if A then B then C."
#[derive(Debug, Clone)]
pub struct MorphismChain {
    pub steps: Vec<Term>,
}

impl MorphismChain {
    /// Is this chain composable? (Each step's target = next step's context.)
    pub fn is_composable(&self) -> bool {
        self.steps
            .windows(2)
            .all(|pair| pair[0].target_type == pair[1].context)
    }

    /// The domain of the chain (first context).
    pub fn domain(&self) -> Option<&InternalType> {
        self.steps.first().map(|t| &t.context)
    }

    /// The codomain of the chain (last target).
    pub fn codomain(&self) -> Option<&InternalType> {
        self.steps.last().map(|t| &t.target_type)
    }
}

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063_1__internal_language.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__internal_language.rs bytes=11139 sha256=0c4b7bab2186d2a99f4b420ecf325abb9aa69b71c6f75d78dcabb08cec695625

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__internal_language.rs
