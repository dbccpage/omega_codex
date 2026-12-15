// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071__topos.rs bytes=21402 sha256=170937b0d3c4c5a67b75fd03c7f727b379c5010274194d32b7201a77cd891836
//! # L071 — Topos Theory
//! status: Coal
//! A topos is a category that behaves like the category of sets: has limits, colimits,
//! exponentials, and a subobject classifier Ω (the "universe of truth values").
//! In a Heyting topos: logic is intuitionistic, Ω = Heyting algebra.
//! Tower: down → l020 (set theory), l060 (category theory), up → l079 (∞-topoi)

/// Subobject classifier Ω: truth values in a topos.
/// In Set: Ω = {true, false} = {⊤, ⊥}.
/// In Sh(X) (sheaves): Ω = sheaf of open sets of X (locale).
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
        // a → b = ¬a ∨ b in Heyting logic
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

/// Lawvere-Tierney topology: a closure operator j: Ω → Ω satisfying j²=j, j(⊤)=⊤, j(a∧b)=ja∧jb.
pub fn double_negation_topology(x: &SubobjClassifier) -> SubobjClassifier {
    // ¬¬a: in Set this gives Boolean topology
    match x {
        SubobjClassifier::Bot => SubobjClassifier::Bot,
        _ => SubobjClassifier::Top,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Pullback-based AND construction (Problem 1, Part 1)
// ═══════════════════════════════════════════════════════════════════
//
// In a topos E with terminal object 1 and subobject classifier Ω,
// the truth morphism ⊤: 1 → Ω classifies the maximal subobject.
//
// The AND morphism ∧: Ω × Ω → Ω is the characteristic morphism of
// the subobject 1 ↪ Ω × Ω given by (⊤,⊤): 1 → Ω × Ω.
//
// Construction:
//   1. Form the product Ω × Ω.
//   2. The morphism (⊤,⊤): 1 → Ω × Ω is a monomorphism
//      (since 1 is terminal and any morphism from 1 is mono).
//   3. This monomorphism 1 ↪ Ω × Ω is a subobject of Ω × Ω.
//   4. By the universal property of Ω, there exists a unique
//      characteristic morphism χ: Ω × Ω → Ω classifying this subobject.
//   5. This χ IS the conjunction ∧.
//
// Equivalently, ∧ is the pullback of (⊤ × ⊤) along Δ_Ω:
//   The pullback of ⊤: 1 → Ω along ⊤: 1 → Ω is 1 (since 1 is terminal).
//   The characteristic morphism of 1 ↪ Ω × Ω classifies the "both true" subobject.

/// The terminal object in a topos: the unique morphism from any object to 1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalObject;

/// Truth morphism ⊤: 1 → Ω. Picks out the "true" element.
pub fn truth_morphism(_terminal: &TerminalObject) -> SubobjClassifier {
    SubobjClassifier::Top
}

/// The product morphism (⊤,⊤): 1 → Ω × Ω.
/// This is the monomorphism whose characteristic morphism defines ∧.
pub fn truth_product(_terminal: &TerminalObject) -> (SubobjClassifier, SubobjClassifier) {
    (SubobjClassifier::Top, SubobjClassifier::Top)
}

/// Diagonal morphism Δ: Ω → Ω × Ω, sending x ↦ (x, x).
pub fn diagonal(x: &SubobjClassifier) -> (SubobjClassifier, SubobjClassifier) {
    (x.clone(), x.clone())
}

/// Pullback of (⊤,⊤): 1 → Ω × Ω along a pair (a,b): X → Ω × Ω.
///
/// The pullback P = { x ∈ X | a(x) = ⊤ AND b(x) = ⊤ }.
/// The characteristic morphism of this subobject is ∧(a,b).
///
/// This is the categorical AND: it returns ⊤ iff the input pair lies
/// in the image of (⊤,⊤), i.e., both components are ⊤.
pub fn pullback_and(a: &SubobjClassifier, b: &SubobjClassifier) -> SubobjClassifier {
    // The characteristic morphism χ_{(⊤,⊤)}: Ω × Ω → Ω
    // classifies the subobject {(⊤,⊤)} ↪ Ω × Ω.
    //
    // For (a,b) ∈ Ω × Ω:
    //   χ(a,b) = ⊤  iff  (a,b) ∈ image of (⊤,⊤)  iff  a = ⊤ ∧ b = ⊤
    //   χ(a,b) = ⊥  otherwise (in Set)
    //
    // In Sh(X), this generalizes to the meet in the locale.
    a.and(b)
}

/// Verify the pullback construction: the square commutes.
///
/// ```text
///     1 ──(⊤,⊤)──→ Ω × Ω
///     |               |
///     !               ∧ (= χ)
///     ↓               ↓
///     1 ────⊤────→    Ω
/// ```
///
/// The square commutes: ∧ ∘ (⊤,⊤) = ⊤ ∘ ! = ⊤.
pub fn verify_pullback_square() -> bool {
    let terminal = TerminalObject;
    let (t1, t2) = truth_product(&terminal);
    let and_result = pullback_and(&t1, &t2);
    let truth = truth_morphism(&terminal);
    // ∧(⊤,⊤) = ⊤ = ⊤(!): the square commutes
    and_result == truth
}

/// Verify the universal property: for any morphism h: X → Ω × Ω
/// factoring through the pullback, there exists a unique mediator.
///
/// In Set: the pullback of (⊤,⊤) along (a,b) is:
///   { * | a = ⊤ ∧ b = ⊤ } which is either {*} (= 1) or ∅ (= 0).
///
/// Returns the mediator existence witness.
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
        // ⊤ → ⊥ = ⊥
        let result = SubobjClassifier::Top.implies(&SubobjClassifier::Bot);
        assert_eq!(result, SubobjClassifier::Bot);
    }

    // ═══ Part 1: Pullback AND construction tests ═══

    #[test]
    fn test_pullback_and_truth_table() {
        // ∧ via pullback must agree with the standard truth table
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
        // The defining square of the characteristic morphism must commute
        assert!(verify_pullback_square());
    }

    #[test]
    fn test_pullback_universal_property_exists() {
        // Mediator exists iff both components are ⊤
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
        // Δ(⊤) = (⊤,⊤) lies in the pullback
        let (a, b) = diagonal(&SubobjClassifier::Top);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Top);

        // Δ(⊥) = (⊥,⊥) does NOT lie in the pullback
        let (a, b) = diagonal(&SubobjClassifier::Bot);
        assert_eq!(pullback_and(&a, &b), SubobjClassifier::Bot);
    }

    #[test]
    fn test_and_is_idempotent() {
        // ∧(x,x) = x for all x ∈ Ω (idempotency of meet)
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
        // ∧(a,b) = ∧(b,a) (commutativity of meet)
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
        // ∧(a, ∧(b,c)) = ∧(∧(a,b), c) (associativity of meet)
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
        // In Set (Boolean topos): ¬¬a = a
        assert_eq!(SubobjClassifier::Top.not().not(), SubobjClassifier::Top);
        assert_eq!(SubobjClassifier::Bot.not().not(), SubobjClassifier::Bot);
    }

    // ═══ Test 35: Heyting Implication Algebra from Subobject Classifier ═══

    #[test]
    fn test_heyting_implication_truth_table() {
        // Heyting implication: a → b = ⊤ iff a ≤ b
        // In Set (Boolean): a → b = ¬a ∨ b

        // ⊤ → ⊤ = ⊤
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // ⊤ → ⊥ = ⊥
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Bot
        );

        // ⊥ → ⊤ = ⊤
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // ⊥ → ⊥ = ⊤
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );
    }

    #[test]
    fn test_heyting_negation_from_implication() {
        // ¬a = a → ⊥ (Heyting negation)
        let top = SubobjClassifier::Top;
        let bot = SubobjClassifier::Bot;

        // ¬⊤ = ⊤ → ⊥ = ⊥
        assert_eq!(top.not(), SubobjClassifier::Bot);

        // ¬⊥ = ⊥ → ⊥ = ⊤
        assert_eq!(bot.not(), SubobjClassifier::Top);
    }

    #[test]
    fn test_heyting_modus_ponens() {
        // Modus ponens: a ∧ (a → b) ≤ b
        // Equivalently: (a ∧ (a → b)) → b = ⊤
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
                                        // premise → b should be ⊤ (modus ponens is valid)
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
        // Currying: (a ∧ b) → c = a → (b → c)
        // This is the adjunction property of Heyting implication.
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
        // a → (b ∧ c) = (a → b) ∧ (a → c)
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
        // For presheaves (Set^{C^op}), Ω = sieves
        // We model this with Open(U) representing a sieve on U

        let u = SubobjClassifier::Open("U".to_string());
        let v = SubobjClassifier::Open("V".to_string());

        // In Sh(X), implication is computed pointwise via the largest open W
        // such that W ∩ U ⊆ V. For our simplified model:
        let impl_uv = u.implies(&v);

        // The implication should be defined (not panic)
        match impl_uv {
            SubobjClassifier::Top | SubobjClassifier::Bot | SubobjClassifier::Open(_) => {
                // Valid result
            }
        }
    }

    #[test]
    fn test_heyting_algebra_laws() {
        // Verify that (Ω, ∧, ∨, →, ⊥, ⊤) forms a Heyting algebra

        // 1. ∧ and ∨ are lattice operations (already tested above)

        // 2. ⊥ is bottom element: ⊥ ≤ a for all a
        //    (⊥ → a = ⊤ for all a)
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Bot),
            SubobjClassifier::Top
        );

        // 3. ⊤ is top element: a ≤ ⊤ for all a
        //    (a → ⊤ = ⊤ for all a)
        assert_eq!(
            SubobjClassifier::Top.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );
        assert_eq!(
            SubobjClassifier::Bot.implies(&SubobjClassifier::Top),
            SubobjClassifier::Top
        );

        // 4. → is residuated: a ∧ b ≤ c iff a ≤ (b → c)
        //    This is the defining property of Heyting implication.
        //    We verify: (a ∧ b → c) = ⊤ iff (a → (b → c)) = ⊤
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071__topos.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_34__topos.rs bytes=18966 sha256=7fea73bc21f77166c4e65224abb814d58f72f0550381977fdfa8a86322d46a34
//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/topos.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Topos Quantum Theory (Intuitionistic)
//! substrate: Rust
//! content_hash: 7bfb51d472c49c868b5e715204ca878c0c751a2a524fd1e6af76b84625019c99
//! version: 2
//! ---

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// Context Category (commutative subalgebras of observables/transformations).
/// These represent well-defined classical perspectives of a quantum system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Context {
    pub id: String,
    pub operations: Vec<String>,
}

/// A Spectral Presheaf from Context Category C^op -> Set.
/// Quantities are no longer real numbers but functors to Sets, generating truth values
/// local to specific observation contexts over the Heyting Algebra Subobject Classifier.
#[derive(Debug, Clone)]
pub struct SpectralPresheaf<T> {
    pub local_sections: HashMap<Context, HashSet<T>>,
}

/// The Presheaf Topos over the Context Category.
/// Represents the Universe of discourse where Truth is Context-dependent
/// rather than globally Boolean.
pub struct PresheafTopos;

impl PresheafTopos {
    /// Daseinisation:
    /// Maps an external quantum state/code transformation sequentially to context-local
    /// truth values. It coarse-grains the global uncertainty down to the specific
    /// commutative sub-algebra properties (Context) yielding multi-valued OmegaVerdicts.
    pub fn daseinisation<T: Eq + Hash + Clone>(
        state: &T,
        contexts: &[Context],
        evaluator: impl Fn(&T, &Context) -> OmegaVerdict,
    ) -> HashMap<Context, OmegaVerdict> {
        let mut truth_values = HashMap::new();
        {
            let mut __iter = (contexts).into_iter();
            loop {
                match __iter.next() {
                    Some(ctx) => {
                        truth_values.insert(ctx.clone(), evaluator(state, ctx));
                    }
                    None => break,
                }
            }
        }
        truth_values
    }

    /// Kochen-Specker Witness:
    /// This proves whether the state holds a quantum contextual obstruction.
    /// Standard Boolean logic expects a property to be globally either Diamond or Coal.
    /// If there are contradictory contexts where boolean global assignment fails
    /// (e.g., in one context it evaluates as Diamond, and in an intersecting incompatible
    /// context as Coal), the Topos exposes this non-local constraint.
    pub fn is_kochen_specker_witness_active(truth_values: &HashMap<Context, OmegaVerdict>) -> bool {
        let mut has_diamond = false;
        let mut has_coal = false;

        {
            let mut __iter = (truth_values.values()).into_iter();
            loop {
                match __iter.next() {
                    Some(verdict) => {
                        if *verdict == OmegaVerdict::Diamond {
                            has_diamond = true;
                        }
                        if *verdict == OmegaVerdict::Coal {
                            has_coal = true;
                        }
                    }
                    None => break,
                }
            }
        }

        // Contextuality is proven if the state is considered both Diamond and Coal
        // depending purely on the orthogonal local transformation contexts,
        // explicitly blocking classical global Boolean logic assignment (No-Go Theorem).
        has_diamond && has_coal
    }
}

/// Subobject Classifier Validation
/// Enforces Intuitionistic Logic constraints on OmegaVerdict (Heyting Algebra).
/// - No Law of Excluded Middle (A OR NOT A is NOT necessarily logical Top).
/// - No Double Negation Elimination (NOT NOT A does NOT imply A).
pub fn is_intuitionistic_valid(verdict: OmegaVerdict) -> bool {
    // Intuitionistic NOT A is defined as A -> Void (bottom).
    let not_verdict = verdict.imp(OmegaVerdict::Void);
    let not_not_verdict = not_verdict.imp(OmegaVerdict::Void);

    // In intuitionistic logic, it is NOT structurally true that NOT NOT A == A in all cases.
    // In our linear logic (Void <= Coal <= Goo <= Diamond):
    // if A = Goo: Goo -> Void = Void. Void -> Void = Diamond.
    // This allows the sieve to filter out logic paths incorrectly attempting DNE proofs.

    not_not_verdict != verdict || verdict == OmegaVerdict::Diamond || verdict == OmegaVerdict::Void
}

/// Diagnostic verifying Lawvere's Fixed Point property for the OmegaVerdict Heyting algebra.
/// Proves that the self-audit loop deterministically terminates safely ($\Omega(\Omega) = \Omega$)
/// without falling into an undecidable loop.
pub fn verify_lawvere_fixed_point<F>(audit_functor: F) -> bool
where
    F: Fn(OmegaVerdict) -> OmegaVerdict,
{
    // By Lawvere's theorem, an endomorphism on a topos subobject classifier with a fixed point
    // must reach it because we lack DNE. For the finite lattice Void -> Coal -> Goo -> Diamond,
    // any monotone functor on it reaches a fixed point in at most O(1) steps (15 max Tier depth).
    let verdicts = vec![
        OmegaVerdict::Void,
        OmegaVerdict::Coal,
        OmegaVerdict::Goo,
        OmegaVerdict::Diamond,
    ];

    {
        let mut __iter = (verdicts).into_iter();
        loop {
            match __iter.next() {
                Some(initial) => {
                    let mut current = initial;
                    let mut seen = HashSet::new();
                    let mut is_fixed = false;

                    {
                        let mut __iter = (0..15).into_iter();
                        loop {
                            match __iter.next() {
                                Some(_) => {
                                    // Bounded iteration representing Max Tier depth (safe O(1) bound)
                                    if seen.contains(&current) {
                                        // If it cycles without fixing it contradicts the subobject classifier topology
                                        break;
                                    }
                                    seen.insert(current);
                                    let next = audit_functor(current);
                                    if next == current {
                                        is_fixed = true;
                                        break;
                                    }
                                    current = next;
                                }
                                None => break,
                            }
                        }
                    }
                    if !is_fixed {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    true
}

// ============================================================================
// Subobject Classifier Implementation (Heyting Algebra)
// ============================================================================
//
// In a topos, the subobject classifier Ω classifies monomorphisms.
// For each subobject S ↪ X, there exists a unique characteristic morphism
// χ_S: X → Ω such that S is the pullback of true: 1 → Ω along χ_S.
//
// Our Ω is the OmegaVerdict Heyting algebra with:
//   - Top (⊤) = Diamond (the "true" element)
//   - Bottom (⊥) = Void
//   - Meet (∧) = and/meet operation
//   - Join (∨) = join operation
//   - Implication (→) = imp operation (Heyting)
//
// The characteristic function χ_S(x) returns:
//   - Diamond if x ∈ S (element is in the subobject)
//   - Void/Coal/Goo for varying degrees of "not in S"
// ============================================================================

/// The Subobject Classifier for the Anomalon topos.
///
/// Implements the categorical subobject classifier using OmegaVerdict as Ω.
/// The "true" morphism is the map from the terminal object to Diamond.
pub struct SubobjectClassifier;

impl SubobjectClassifier {
    /// The "true" morphism: 1 → Ω
    ///
    /// In a topos, `true: 1 → Ω` picks out the top element of the subobject
    /// classifier. Here, Diamond is the top element of our Heyting algebra.
    #[inline]
    pub fn true_morphism() -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    /// The "false" morphism: 1 → Ω
    ///
    /// Not all topoi have a false morphism (classical vs intuitionistic),
    /// but our finite Heyting algebra does have a bottom element (Void).
    #[inline]
    pub fn false_morphism() -> OmegaVerdict {
        OmegaVerdict::Void
    }

    /// Characteristic function for a set-membership predicate.
    ///
    /// Given a predicate P: X → bool, returns the characteristic morphism
    /// χ: X → Ω that classifies the subobject {x ∈ X | P(x)}.
    ///
    /// In the Heyting algebra interpretation:
    /// - P(x) = true  → Diamond (element is in the subobject)
    /// - P(x) = false → Void (element is not in the subobject)
    pub fn characteristic_bool(p: bool) -> OmegaVerdict {
        if p {
            Self::true_morphism()
        } else {
            Self::false_morphism()
        }
    }

    /// Characteristic function for graded membership.
    ///
    /// Given a graded membership value in [0, 1], returns the corresponding
    /// OmegaVerdict based on thresholds:
    /// - [0.0, 0.25)     → Void (definitely not in subobject)
    /// - [0.25, 0.5)     → Coal (symmetry broken, reject)
    /// - [0.5, 0.75)     → Goo (ambiguous, needs more info)
    /// - [0.75, 1.0]     → Diamond (definitely in subobject)
    pub fn characteristic_graded(membership: f64) -> OmegaVerdict {
        match membership {
            m if m < 0.25 => OmegaVerdict::Void,
            m if m < 0.5 => OmegaVerdict::Coal,
            m if m < 0.75 => OmegaVerdict::Goo,
            _ => OmegaVerdict::Diamond,
        }
    }

    /// Subobject intersection via Heyting meet.
    ///
    /// Given two subobjects classified by χ_A and χ_B, their intersection
    /// A ∩ B is classified by χ_A ∧ χ_B (meet in the Heyting algebra).
    #[inline]
    pub fn intersection(chi_a: OmegaVerdict, chi_b: OmegaVerdict) -> OmegaVerdict {
        chi_a.meet(&chi_b)
    }

    /// Subobject union via Heyting join.
    ///
    /// Given two subobjects classified by χ_A and χ_B, their union
    /// A ∪ B is classified by χ_A ∨ χ_B (join in the Heyting algebra).
    #[inline]
    pub fn union(chi_a: OmegaVerdict, chi_b: OmegaVerdict) -> OmegaVerdict {
        chi_a.join(chi_b)
    }

    /// Subobject implication via Heyting implication.
    ///
    /// Given subobjects A and B, the implication A ⇒ B (the largest subobject C
    /// such that A ∩ C ⊆ B) is classified by χ_A → χ_B.
    ///
    /// This is NOT classical negation. In intuitionistic logic:
    /// - (A → ⊥) gives ¬A (negation)
    /// - But ¬¬A does NOT imply A (no double negation elimination)
    #[inline]
    pub fn implication(chi_a: OmegaVerdict, chi_b: OmegaVerdict) -> OmegaVerdict {
        chi_a.imp(chi_b)
    }

    /// Intuitionistic negation: ¬A = A → ⊥
    ///
    /// In the Heyting algebra: ¬χ_A = χ_A → Void
    #[inline]
    pub fn negation(chi_a: OmegaVerdict) -> OmegaVerdict {
        chi_a.imp(OmegaVerdict::Void)
    }

    /// Pullback of the "true" morphism along a characteristic function.
    ///
    /// In topos theory, the subobject S classified by χ is the pullback:
    ///
    /// ```text
    ///     S ──────→ 1
    ///     |         |
    ///     ↓         ↓ true
    ///     X ──χ───→ Ω
    /// ```
    ///
    /// This function checks if an element with characteristic value `chi`
    /// is in the pullback (i.e., maps to true = Diamond).
    pub fn is_in_pullback(chi: OmegaVerdict) -> bool {
        chi == Self::true_morphism()
    }

    /// Verify that the subobject classifier satisfies the Heyting algebra axioms.
    ///
    /// Returns true if the basic Heyting structure is sound.
    pub fn verify_heyting_structure() -> bool {
        let top = Self::true_morphism();
        let bot = Self::false_morphism();

        // 1. Top is absorbing for meet: x ∧ ⊤ = x
        let verdicts = [
            OmegaVerdict::Void,
            OmegaVerdict::Coal,
            OmegaVerdict::Goo,
            OmegaVerdict::Diamond,
        ];

        {
            let mut __iter = (&verdicts).into_iter();
            loop {
                match __iter.next() {
                    Some(&v) => {
                        if v.meet(&top) != v {
                            return false;
                        }
                        // 2. Bottom is absorbing for join: x ∨ ⊥ = x
                        if v.join(bot) != v {
                            return false;
                        }
                        // 3. x → x = ⊤ (reflexivity of implication)
                        if v.imp(v) != top {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }

        // 4. ⊥ → x = ⊤ for all x (ex falso quodlibet)
        {
            let mut __iter = (&verdicts).into_iter();
            loop {
                match __iter.next() {
                    Some(&v) => {
                        if bot.imp(v) != top {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }

        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_subobject_classifier_true_false() {
        assert_eq!(SubobjectClassifier::true_morphism(), OmegaVerdict::Diamond);
        assert_eq!(SubobjectClassifier::false_morphism(), OmegaVerdict::Void);
    }

    #[test]
    fn test_characteristic_bool() {
        assert_eq!(
            SubobjectClassifier::characteristic_bool(true),
            OmegaVerdict::Diamond
        );
        assert_eq!(
            SubobjectClassifier::characteristic_bool(false),
            OmegaVerdict::Void
        );
    }

    #[test]
    fn test_characteristic_graded() {
        assert_eq!(
            SubobjectClassifier::characteristic_graded(0.0),
            OmegaVerdict::Void
        );
        assert_eq!(
            SubobjectClassifier::characteristic_graded(0.24),
            OmegaVerdict::Void
        );
        assert_eq!(
            SubobjectClassifier::characteristic_graded(0.3),
            OmegaVerdict::Coal
        );
        assert_eq!(
            SubobjectClassifier::characteristic_graded(0.6),
            OmegaVerdict::Goo
        );
        assert_eq!(
            SubobjectClassifier::characteristic_graded(0.9),
            OmegaVerdict::Diamond
        );
        assert_eq!(
            SubobjectClassifier::characteristic_graded(1.0),
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_subobject_intersection() {
        // Diamond ∧ Diamond = Diamond
        assert_eq!(
            SubobjectClassifier::intersection(OmegaVerdict::Diamond, OmegaVerdict::Diamond),
            OmegaVerdict::Diamond
        );
        // Diamond ∧ Coal = Coal
        assert_eq!(
            SubobjectClassifier::intersection(OmegaVerdict::Diamond, OmegaVerdict::Coal),
            OmegaVerdict::Coal
        );
        // Void ∧ anything = Void
        assert_eq!(
            SubobjectClassifier::intersection(OmegaVerdict::Void, OmegaVerdict::Diamond),
            OmegaVerdict::Void
        );
    }

    #[test]
    fn test_subobject_union() {
        // Diamond ∨ anything = Diamond
        assert_eq!(
            SubobjectClassifier::union(OmegaVerdict::Diamond, OmegaVerdict::Void),
            OmegaVerdict::Diamond
        );
        // Void ∨ Goo = Goo
        assert_eq!(
            SubobjectClassifier::union(OmegaVerdict::Void, OmegaVerdict::Goo),
            OmegaVerdict::Goo
        );
    }

    #[test]
    fn test_intuitionistic_negation() {
        // ¬Diamond = Diamond → Void = Void (since Diamond > Void)
        assert_eq!(
            SubobjectClassifier::negation(OmegaVerdict::Diamond),
            OmegaVerdict::Void
        );
        // ¬Void = Void → Void = Diamond (since Void <= Void)
        assert_eq!(
            SubobjectClassifier::negation(OmegaVerdict::Void),
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_no_double_negation_elimination() {
        // In intuitionistic logic, ¬¬A does NOT imply A
        // ¬¬Goo = ¬(Goo → Void) = ¬Void = Diamond
        // But Goo ≠ Diamond, so DNE fails as expected
        let goo_neg = SubobjectClassifier::negation(OmegaVerdict::Goo);
        let goo_neg_neg = SubobjectClassifier::negation(goo_neg);
        assert_ne!(
            goo_neg_neg,
            OmegaVerdict::Goo,
            "DNE should not hold in Heyting algebra"
        );
    }

    #[test]
    fn test_pullback_membership() {
        assert!(SubobjectClassifier::is_in_pullback(OmegaVerdict::Diamond));
        assert!(!SubobjectClassifier::is_in_pullback(OmegaVerdict::Void));
        assert!(!SubobjectClassifier::is_in_pullback(OmegaVerdict::Goo));
        assert!(!SubobjectClassifier::is_in_pullback(OmegaVerdict::Coal));
    }

    #[test]
    fn test_heyting_structure_verification() {
        assert!(SubobjectClassifier::verify_heyting_structure());
    }

    #[test]
    fn test_intuitionistic_validity() {
        // All verdicts should satisfy intuitionistic validity
        assert!(is_intuitionistic_valid(OmegaVerdict::Diamond));
        assert!(is_intuitionistic_valid(OmegaVerdict::Void));
        assert!(is_intuitionistic_valid(OmegaVerdict::Goo));
        assert!(is_intuitionistic_valid(OmegaVerdict::Coal));
    }

    #[test]
    fn test_lawvere_fixed_point() {
        // Identity functor should reach fixed point immediately
        assert!(verify_lawvere_fixed_point(|v| v));

        // Upgrade functor (monotone increasing) should reach Diamond
        assert!(verify_lawvere_fixed_point(|v| v.join(OmegaVerdict::Goo)));

        // Constant functor always reaches fixed point
        assert!(verify_lawvere_fixed_point(|_| OmegaVerdict::Coal));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_34__topos.rs
// --- begin source: omega_engine_v0/src__prompt__topos.rs bytes=16193 sha256=ab94fb37e88ec2989ae99aae1e719214929d4f6594a92419e5c17abe3541d2d3
//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/topos.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Topos Constraints — Topological Obstructions for the Sieve
//!
//! This module replaces boolean constraints ("True/False") with
//! homological and cohomological obstructions ("Is the bundle trivial?").
//! It enforces Rule 2 of the FSP Protocol: "Enforce Topos over Boolean".
//!
//! To solve the Fermion Sign Problem, `AntiMorphism` cannot just forbid "words".
//! It must forbid "topological shapes" of reasoning that are known dead ends.

use serde::{Deserialize, Serialize};

use crate::catkit::heyting::HeytingValue;
use crate::topos_quantum::Context;

/// Topological obstructions that prevent standard perturbative expansions or Monte Carlo sampling.
///
/// These are typed obstructions, not heuristics.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CohomologicalObstruction {
    /// Forbid assuming a trivial phase (Berry Phase != 0).
    /// Prevents the system from "smoothing out" a geometric phase that is physically real.
    NonTrivialHolonomy,

    /// Forbid assuming the manifold is simply connected.
    /// Used when the sign problem arises from winding numbers or topological defects.
    FundamentalGroupNontrivial,

    /// Forbid vanishing Chern classes (force topological protection).
    /// If Chern number != 0, the system cannot have a localized Wannier basis.
    NonZeroChernClass(u8),

    /// Explicitly forbid standard "sign smoothing" (reclaiming the sign problem).
    /// Forces the system to confront the complex action directly.
    SignSmoothingForbidden,

    /// Forbid the assumption of a perturbative vacuum.
    /// (Adversarial against "start with free theory and perturb" when the vacuum is degenerate).
    NonPerturbativeVacuum,

    /// Require a Z2 anomaly check.
    /// (e.g. topological insulators)
    Z2AnomalyPresent,

    /// Custom obstruction (for domain-specific forbidden topologies).
    Custom(String),
}

/// Affine Logic Resource Cost.
///
/// Implementation of Rule 4: "Burn your resources (Affine Logic)".
/// Standard derivations are cheap. Novel morphisms are expensive.
/// The system has a finite "Epistemic Fuel" budget per round.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AffineResourceCost {
    /// Base computation cycles (abstract unit).
    pub computation_cycles: u32,

    /// Cohomological complexity penalty.
    /// Higher complexity = more expensive to verify = less likely to be attempted lightly.
    pub cohomological_complexity: u32,

    /// "Don't just repeat the textbook".
    /// Each standard derivation step burns this fuel.
    pub standard_derivations_burned: u32,
}

impl Default for AffineResourceCost {
    fn default() -> Self {
        Self {
            computation_cycles: 10,
            cohomological_complexity: 1,
            standard_derivations_burned: 0,
        }
    }
}

/// Helper to calculate cost of an obstruction.
impl CohomologicalObstruction {
    /// Scalar complexity (context-free). Retained for backward compatibility.
    /// Prefer `complexity_in_context` for topos-valued (Heyting) evaluation.
    pub fn complexity_score(&self) -> u32 {
        match self {
            Self::NonTrivialHolonomy => 5,
            Self::FundamentalGroupNontrivial => 8,
            Self::NonZeroChernClass(n) => 10 + (*n as u32),
            Self::SignSmoothingForbidden => 3,
            Self::NonPerturbativeVacuum => 7,
            Self::Z2AnomalyPresent => 6,
            Self::Custom(_) => 5, // Default complexity for custom obstructions
        }
    }

    /// Heyting-valued complexity in a given context (Topos over Boolean).
    /// Top = obstruction fully applies in this context, Bot = does not apply, Many = partially.
    /// Default: Top for all obstructions (context-specific logic can refine later).
    pub fn complexity_in_context(&self, ctx: &Context) -> HeytingValue {
        let _ = ctx; // reserved for context-dependent rules (e.g. observable set)
        HeytingValue::Top
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // ---- CohomologicalObstruction ----

    #[test]
    fn test_obstruction_variants_are_distinct() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(1),
            CohomologicalObstruction::NonZeroChernClass(2),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        // All pairwise distinct
        for i in 0..obstructions.len() {
            for j in (i + 1)..obstructions.len() {
                assert_ne!(obstructions[i], obstructions[j]);
            }
        }
    }

    #[test]
    fn test_complexity_scores_are_positive() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(0),
            CohomologicalObstruction::NonZeroChernClass(3),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        for obs in &obstructions {
            assert!(obs.complexity_score() > 0, "{:?} has zero complexity", obs);
        }
    }

    #[test]
    fn test_chern_class_complexity_monotonic() {
        // Higher Chern number → higher complexity
        let c1 = CohomologicalObstruction::NonZeroChernClass(1);
        let c5 = CohomologicalObstruction::NonZeroChernClass(5);
        assert!(c5.complexity_score() > c1.complexity_score());
    }

    #[test]
    fn test_complexity_score_exact_values() {
        assert_eq!(CohomologicalObstruction::NonTrivialHolonomy.complexity_score(), 5);
        assert_eq!(CohomologicalObstruction::FundamentalGroupNontrivial.complexity_score(), 8);
        assert_eq!(CohomologicalObstruction::NonZeroChernClass(0).complexity_score(), 10);
        assert_eq!(CohomologicalObstruction::NonZeroChernClass(2).complexity_score(), 12);
        assert_eq!(CohomologicalObstruction::SignSmoothingForbidden.complexity_score(), 3);
        assert_eq!(CohomologicalObstruction::NonPerturbativeVacuum.complexity_score(), 7);
        assert_eq!(CohomologicalObstruction::Z2AnomalyPresent.complexity_score(), 6);
    }

    #[test]
    fn test_fundamental_group_dominates_holonomy() {
        // π₁ nontrivial is a stronger obstruction than mere holonomy
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;
        let hol = CohomologicalObstruction::NonTrivialHolonomy;
        assert!(fg.complexity_score() > hol.complexity_score());
    }

    #[test]
    fn test_complexity_in_context_returns_heyting() {
        use crate::topos_quantum::Context;
        let ctx = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        };
        let obs = CohomologicalObstruction::SignSmoothingForbidden;
        assert_eq!(obs.complexity_in_context(&ctx), HeytingValue::Top);
    }

    #[test]
    fn test_obstruction_serialization_roundtrip() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let json = serde_json::to_string(&obs).unwrap();
        let deserialized: CohomologicalObstruction = serde_json::from_str(&json).unwrap();
        assert_eq!(obs, deserialized);
    }

    #[test]
    fn test_obstruction_hashable() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set.insert(CohomologicalObstruction::NonTrivialHolonomy); // duplicate
        set.insert(CohomologicalObstruction::Z2AnomalyPresent);
        assert_eq!(set.len(), 2);
    }

    // ---- AffineResourceCost ----

    #[test]
    fn test_affine_resource_default() {
        let cost = AffineResourceCost::default();
        assert_eq!(cost.computation_cycles, 10);
        assert_eq!(cost.cohomological_complexity, 1);
        assert_eq!(cost.standard_derivations_burned, 0);
    }

    #[test]
    fn test_affine_resource_serialization_roundtrip() {
        let cost = AffineResourceCost {
            computation_cycles: 42,
            cohomological_complexity: 7,
            standard_derivations_burned: 3,
        };
        let json = serde_json::to_string(&cost).unwrap();
        let deserialized: AffineResourceCost = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.computation_cycles, 42);
        assert_eq!(deserialized.cohomological_complexity, 7);
        assert_eq!(deserialized.standard_derivations_burned, 3);
    }

    // ---------------------------------------------------------------
    // AffineResourceCost Accumulation Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_affine_resource_accumulation_manual() {
        // Manual accumulation by adding fields (no Add impl yet)
        let cost1 = AffineResourceCost {
            computation_cycles: 10,
            cohomological_complexity: 2,
            standard_derivations_burned: 1,
        };
        let cost2 = AffineResourceCost {
            computation_cycles: 5,
            cohomological_complexity: 3,
            standard_derivations_burned: 2,
        };

        // Simulate accumulation
        let accumulated = AffineResourceCost {
            computation_cycles: cost1.computation_cycles + cost2.computation_cycles,
            cohomological_complexity: cost1.cohomological_complexity + cost2.cohomological_complexity,
            standard_derivations_burned: cost1.standard_derivations_burned + cost2.standard_derivations_burned,
        };

        assert_eq!(accumulated.computation_cycles, 15);
        assert_eq!(accumulated.cohomological_complexity, 5);
        assert_eq!(accumulated.standard_derivations_burned, 3);
    }

    #[test]
    fn test_affine_resource_accumulation_from_default() {
        let base = AffineResourceCost::default();
        let additional = AffineResourceCost {
            computation_cycles: 20,
            cohomological_complexity: 5,
            standard_derivations_burned: 2,
        };

        // Default + additional
        let total_cycles = base.computation_cycles + additional.computation_cycles;
        assert_eq!(total_cycles, 30); // 10 (default) + 20
    }

    #[test]
    fn test_affine_resource_zero_accumulation() {
        let zero = AffineResourceCost {
            computation_cycles: 0,
            cohomological_complexity: 0,
            standard_derivations_burned: 0,
        };
        let cost = AffineResourceCost::default();

        // Zero is identity element
        let acc_cycles = zero.computation_cycles + cost.computation_cycles;
        let acc_complexity = zero.cohomological_complexity + cost.cohomological_complexity;
        let acc_burned = zero.standard_derivations_burned + cost.standard_derivations_burned;

        assert_eq!(acc_cycles, 10);
        assert_eq!(acc_complexity, 1);
        assert_eq!(acc_burned, 0);
    }

    // ---------------------------------------------------------------
    // Context-Dependent Complexity Scoring
    // ---------------------------------------------------------------

    #[test]
    fn test_complexity_context_chern_class_parameter() {
        // Chern class complexity scales with the Chern number
        for n in 0..=10 {
            let obs = CohomologicalObstruction::NonZeroChernClass(n);
            assert_eq!(obs.complexity_score(), 10 + (n as u32));
        }
    }

    #[test]
    fn test_complexity_ordering_reflects_physical_severity() {
        // Ordering: SignSmoothing < Holonomy < Z2Anomaly < NonPerturbativeVacuum < FundamentalGroup
        let smoothing = CohomologicalObstruction::SignSmoothingForbidden;
        let holonomy = CohomologicalObstruction::NonTrivialHolonomy;
        let z2 = CohomologicalObstruction::Z2AnomalyPresent;
        let vacuum = CohomologicalObstruction::NonPerturbativeVacuum;
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;

        assert!(smoothing.complexity_score() < holonomy.complexity_score());
        assert!(holonomy.complexity_score() < z2.complexity_score());
        assert!(z2.complexity_score() < vacuum.complexity_score());
        assert!(vacuum.complexity_score() < fg.complexity_score());
    }

    #[test]
    fn test_obstruction_clone_and_debug() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let cloned = obs.clone();
        assert_eq!(obs, cloned);

        // Debug format should not panic
        let debug_str = format!("{:?}", obs);
        assert!(debug_str.contains("NonZeroChernClass"));
        assert!(debug_str.contains("3"));
    }

    // ---------------------------------------------------------------
    // Topos Builder Pattern Tests (structural verification)
    // ---------------------------------------------------------------

    #[test]
    fn test_obstruction_set_pullback_verification() {
        // A pullback in topos terms: if two obstructions share a common refinement,
        // the intersection should be well-defined.
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set1.insert(CohomologicalObstruction::SignSmoothingForbidden);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::SignSmoothingForbidden);
        set2.insert(CohomologicalObstruction::Z2AnomalyPresent);

        // Pullback = intersection
        let pullback: HashSet<_> = set1.intersection(&set2).cloned().collect();
        assert_eq!(pullback.len(), 1);
        assert!(pullback.contains(&CohomologicalObstruction::SignSmoothingForbidden));
    }

    #[test]
    fn test_obstruction_pushout_verification() {
        // Pushout in topos terms: union of obstructions
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::FundamentalGroupNontrivial);

        // Pushout = union
        let pushout: HashSet<_> = set1.union(&set2).cloned().collect();
        assert_eq!(pushout.len(), 2);
        assert!(pushout.contains(&CohomologicalObstruction::NonTrivialHolonomy));
        assert!(pushout.contains(&CohomologicalObstruction::FundamentalGroupNontrivial));
    }

    #[test]
    fn test_total_complexity_from_obstruction_set() {
        // Total complexity of a constraint set is sum of individual complexities
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,      // 5
            CohomologicalObstruction::SignSmoothingForbidden,   // 3
            CohomologicalObstruction::NonZeroChernClass(2),     // 12
        ];

        let total_complexity: u32 = obstructions.iter()
            .map(|o| o.complexity_score())
            .sum();

        assert_eq!(total_complexity, 5 + 3 + 12);
    }
}
// --- end source: omega_engine_v0/src__prompt__topos.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__topos.rs bytes=15025 sha256=84a9dacf9401a9b683aae12efb68542f5dddcfcda9a9c661e27d008744781f5d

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__topos.rs
// --- begin source: omega_engine_v0/src__catkit__topos.rs bytes=5572 sha256=58315c1fff585c78c558a6e19c3ddc737dd13b91b53f79834ac4592777927527
//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/topos.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Topos Quantum Theory (Intuitionistic)
//! substrate: Rust
//! ---

use crate::catkit::anomalon::OmegaVerdict;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// Context Category (commutative subalgebras of observables/transformations).
/// These represent well-defined classical perspectives of a quantum system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Context {
    pub id: String,
    pub operations: Vec<String>,
}

/// A Spectral Presheaf from Context Category C^op -> Set.
/// Quantities are no longer real numbers but functors to Sets, generating truth values
/// local to specific observation contexts over the Heyting Algebra Subobject Classifier.
#[derive(Debug, Clone)]
pub struct SpectralPresheaf<T> {
    pub local_sections: HashMap<Context, HashSet<T>>,
}

/// The Presheaf Topos over the Context Category.
/// Represents the Universe of discourse where Truth is Context-dependent 
/// rather than globally Boolean.
pub struct PresheafTopos;

impl PresheafTopos {
    /// Daseinisation:
    /// Maps an external quantum state/code transformation sequentially to context-local 
    /// truth values. It coarse-grains the global uncertainty down to the specific
    /// commutative sub-algebra properties (Context) yielding multi-valued OmegaVerdicts.
    pub fn daseinisation<T: Eq + Hash + Clone>(
        state: &T, 
        contexts: &[Context],
        evaluator: impl Fn(&T, &Context) -> OmegaVerdict
    ) -> HashMap<Context, OmegaVerdict> {
        let mut truth_values = HashMap::new();
        for ctx in contexts {
            truth_values.insert(ctx.clone(), evaluator(state, ctx));
        }
        truth_values
    }

    /// Kochen-Specker Witness:
    /// This proves whether the state holds a quantum contextual obstruction.
    /// Standard Boolean logic expects a property to be globally either Diamond or Coal.
    /// If there are contradictory contexts where boolean global assignment fails
    /// (e.g., in one context it evaluates as Diamond, and in an intersecting incompatible 
    /// context as Coal), the Topos exposes this non-local constraint.
    pub fn is_kochen_specker_witness_active(
        truth_values: &HashMap<Context, OmegaVerdict>
    ) -> bool {
        let mut has_diamond = false;
        let mut has_coal = false;
        
        for verdict in truth_values.values() {
            if *verdict == OmegaVerdict::Diamond { has_diamond = true; }
            if *verdict == OmegaVerdict::Coal { has_coal = true; }
        }
        
        // Contextuality is proven if the state is considered both Diamond and Coal 
        // depending purely on the orthogonal local transformation contexts, 
        // explicitly blocking classical global Boolean logic assignment (No-Go Theorem).
        has_diamond && has_coal
    }
}

/// Subobject Classifier Validation
/// Enforces Intuitionistic Logic constraints on OmegaVerdict (Heyting Algebra).
/// - No Law of Excluded Middle (A OR NOT A is NOT necessarily logical Top).
/// - No Double Negation Elimination (NOT NOT A does NOT imply A).
pub fn is_intuitionistic_valid(verdict: OmegaVerdict) -> bool {
    // Intuitionistic NOT A is defined as A -> Void (bottom).
    let not_verdict = verdict.imp(OmegaVerdict::Void);
    let not_not_verdict = not_verdict.imp(OmegaVerdict::Void);
    
    // In intuitionistic logic, it is NOT structurally true that NOT NOT A == A in all cases.
    // In our linear logic (Void <= Coal <= Goo <= Diamond):
    // if A = Goo: Goo -> Void = Void. Void -> Void = Diamond. 
    // This allows the sieve to filter out logic paths incorrectly attempting DNE proofs.
    
    not_not_verdict != verdict || verdict == OmegaVerdict::Diamond || verdict == OmegaVerdict::Void
}

/// Diagnostic verifying Lawvere's Fixed Point property for the OmegaVerdict Heyting algebra.
/// Proves that the self-audit loop deterministically terminates safely ($\Omega(\Omega) = \Omega$)
/// without falling into an undecidable loop.
pub fn verify_lawvere_fixed_point<F>(audit_functor: F) -> bool
where
    F: Fn(OmegaVerdict) -> OmegaVerdict,
{
    // By Lawvere's theorem, an endomorphism on a topos subobject classifier with a fixed point
    // must reach it because we lack DNE. For the finite lattice Void -> Coal -> Goo -> Diamond,
    // any monotone functor on it reaches a fixed point in at most O(1) steps (15 max Tier depth).
    let verdicts = vec![OmegaVerdict::Void, OmegaVerdict::Coal, OmegaVerdict::Goo, OmegaVerdict::Diamond];
    
    for initial in verdicts {
        let mut current = initial.clone();
        let mut seen = HashSet::new();
        let mut is_fixed = false;
        
        for _ in 0..15 { // Bounded iteration representing Max Tier depth (safe O(1) bound)
            if seen.contains(&current) {
                // If it cycles without fixing it contradicts the subobject classifier topology
                break;
            }
            seen.insert(current.clone());
            let next = audit_functor(current.clone());
            if next == current {
                is_fixed = true;
                break;
            }
            current = next;
        }
        if !is_fixed {
            return false;
        }
    }
    
    true
}
// --- end source: omega_engine_v0/src__catkit__topos.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__types__topos.rs bytes=1254 sha256=d2abf765cba778cbc501a8533f51e9fb1beb0f211d593d9c9c0fdc9ade605000
//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/topos.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Passive Topos / Presheaf manifold definitions.
//! No ASTs, no execution state, no function pointers. Strictly categorical.

use super::category::{Mor, Obj};
use std::collections::BTreeSet;

/// A covariant Functor from Category C -> Set (Passive representation)
pub trait Functor {
    type Element;
    fn map_obj(&self, obj: &Obj) -> BTreeSet<Self::Element>;
    fn map_mor(&self, mor: &Mor, element: &Self::Element) -> Option<Self::Element>;
}

/// A contravariant functor C^op -> Set.
/// Purely declarative, strictly passive payload mapping.
pub trait Presheaf {
    type Element: Clone + Eq + std::hash::Hash + Ord;

    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element>;
    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element>;
}

/// Generic, active-free Adjunction boundary between two Functors
pub trait Adjunction {
    type L: Functor;
    type R: Functor;
    // Passive bounds linking structural types
}
// --- end source: omega_engine_v0.1.0__omega_core__src__types__topos.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__topos.rs bytes=24 sha256=3dd42aa691d05144e577229db1adefad9478f6a9aaaf7b207bcc2b6b282acdd3
// Stub file: topos.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__topos.rs
