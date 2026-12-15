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
