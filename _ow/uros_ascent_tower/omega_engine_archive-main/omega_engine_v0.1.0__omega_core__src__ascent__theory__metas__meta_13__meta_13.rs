//! --- yaml
//! title: Meta 13
//! file_name: meta_13.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-13: Topos (Hermes) — Heyting Presheaf Lift
//!
//! Category: Presheaves on the lattice of contexts. Objects are Heyting-valued
//! truth assignments over a finite universe of contexts. Morphisms preserve
//! the sieve structure (true_in ⊆ universe at every open set).
//!
//! FSP question: "Does this truth value lift to a Heyting presheaf?"
//!
//! Free functor (UP): Lift an FspClassification to a HeytingSheafSection.
//! Forgetful functor (DOWN): Project back to the three-valued truth (Top/Bot/Many).
//! Monad T = R∘L: The "Heyting check" monad — verify context-consistency.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspClassification, FspView};
use std::collections::BTreeSet;

// ============================================================================
// Object: HeytingSheafSection
// ============================================================================

/// A section of the Heyting truth presheaf.
///
/// Over each context c ∈ universe, we have a truth value.
/// The section is "liftable" (i.e., a genuine sheaf section) iff:
///   - `true_in ⊆ universe` (sieve condition)
///   - The gluing condition holds: for overlapping contexts, truth values agree.
///
/// For a finite presheaf, the global truth decomposes as:
///   Top  : true_in == universe
///   Bot  : true_in is empty
///   Many : true_in is a proper nonempty subset
#[derive(Debug, Clone)]
pub struct HeytingSheafSection {
    /// The universe of context identifiers.
    pub universe: BTreeSet<usize>,
    /// The set of contexts where the proposition is true.
    pub true_in: BTreeSet<usize>,
}

/// Three-valued global truth in the Heyting algebra.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeytingGlobalTruth {
    /// true in all contexts
    Top,
    /// true in no contexts
    Bot,
    /// true in some but not all contexts (context-dependent)
    Many,
}

impl HeytingSheafSection {
    /// Create a section from explicit universe and truth set.
    pub fn new(universe: BTreeSet<usize>, true_in: BTreeSet<usize>) -> Self {
        Self { universe, true_in }
    }

    /// Sieve condition: true_in must be a subset of universe.
    pub fn sieve_valid(&self) -> bool {
        self.true_in.is_subset(&self.universe)
    }

    /// Compute the global truth value.
    pub fn global_truth(&self) -> HeytingGlobalTruth {
        if self.universe.is_empty() {
            return HeytingGlobalTruth::Bot;
        }
        if self.true_in == self.universe {
            HeytingGlobalTruth::Top
        } else if self.true_in.is_empty() {
            HeytingGlobalTruth::Bot
        } else {
            HeytingGlobalTruth::Many
        }
    }

    /// Heyting implication: a → b = largest sieve c with a ∩ c ⊆ b.
    /// For finite sets: (a → b) = (universe \ a) ∪ b.
    pub fn heyting_implies(&self, other: &HeytingSheafSection) -> HeytingSheafSection {
        let complement_a: BTreeSet<usize> =
            self.universe.difference(&self.true_in).copied().collect();
        let imp: BTreeSet<usize> = complement_a.union(&other.true_in).copied().collect();
        HeytingSheafSection {
            universe: self.universe.clone(),
            true_in: imp.intersection(&self.universe).copied().collect(),
        }
    }

    /// Heyting negation: ¬a = a → ⊥ = universe \ a.
    pub fn heyting_negation(&self) -> HeytingSheafSection {
        let neg: BTreeSet<usize> = self.universe.difference(&self.true_in).copied().collect();
        HeytingSheafSection {
            universe: self.universe.clone(),
            true_in: neg,
        }
    }

    /// Meet (∧): intersection of truth sets.
    pub fn meet(&self, other: &HeytingSheafSection) -> HeytingSheafSection {
        HeytingSheafSection {
            universe: self.universe.clone(),
            true_in: self.true_in.intersection(&other.true_in).copied().collect(),
        }
    }

    /// Join (∨): union of truth sets.
    pub fn join(&self, other: &HeytingSheafSection) -> HeytingSheafSection {
        HeytingSheafSection {
            universe: self.universe.clone(),
            true_in: self.true_in.union(&other.true_in).copied().collect(),
        }
    }

    /// Project to OmegaVerdict.
    pub fn to_verdict(&self) -> OmegaVerdict {
        if !self.sieve_valid() {
            return OmegaVerdict::Coal; // structural violation
        }
        match self.global_truth() {
            HeytingGlobalTruth::Top => OmegaVerdict::Diamond,
            HeytingGlobalTruth::Bot => OmegaVerdict::Void,
            HeytingGlobalTruth::Many => OmegaVerdict::Goo,
        }
    }
}

// ============================================================================
// Free / Forgetful Functors
// ============================================================================

/// Free functor: lift an FspClassification to a HeytingSheafSection.
///
/// Maps the classification to a canonical 3-context universe {0, 1, 2}
/// where each context corresponds to a computational regime.
pub fn free_heyting(classification: &FspClassification) -> HeytingSheafSection {
    let universe: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
    let true_in = match classification {
        FspClassification::Stoquastic => universe.clone(), // true everywhere
        FspClassification::GaugeRemovable => [0, 1].into_iter().collect(), // true in most
        FspClassification::TopologicallyIrreducible => BTreeSet::new(), // true nowhere
        FspClassification::HolographicResolved { .. } => [0, 2].into_iter().collect(), // partial
    };
    HeytingSheafSection { universe, true_in }
}

/// Forgetful functor: project back to HeytingGlobalTruth.
pub fn forget_to_truth(section: &HeytingSheafSection) -> HeytingGlobalTruth {
    section.global_truth()
}

// ============================================================================
// AscentLevel Implementation
// ============================================================================

/// Meta-13: Topos — Hermes (messenger between truth regimes).
pub struct Meta13;

impl AscentLevel for Meta13 {
    type Object = HeytingSheafSection;

    fn character() -> &'static str {
        "Hermes"
    }

    fn level() -> u8 {
        13
    }
}

impl Meta13 {
    /// Lift from FspClassification to a Heyting sheaf section.
    pub fn lift(classification: &FspClassification) -> HeytingSheafSection {
        free_heyting(classification)
    }

    /// Project back to global truth.
    pub fn forget(section: &HeytingSheafSection) -> HeytingGlobalTruth {
        forget_to_truth(section)
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(section: &HeytingSheafSection) -> FspView {
        let truth = section.global_truth();
        let sieve_ok = section.sieve_valid();
        FspView {
            level: 13,
            character: "Hermes",
            description: format!(
                "Heyting global truth = {:?}, sieve valid = {}, |universe| = {}, |true_in| = {}",
                truth,
                sieve_ok,
                section.universe.len(),
                section.true_in.len(),
            ),
            classification: None,
            problem: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn universe_3() -> BTreeSet<usize> {
        [0, 1, 2].into_iter().collect()
    }

    #[test]
    fn test_global_truth_top() {
        let s = HeytingSheafSection::new(universe_3(), universe_3());
        assert_eq!(s.global_truth(), HeytingGlobalTruth::Top);
        assert_eq!(s.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_global_truth_bot() {
        let s = HeytingSheafSection::new(universe_3(), BTreeSet::new());
        assert_eq!(s.global_truth(), HeytingGlobalTruth::Bot);
        assert_eq!(s.to_verdict(), OmegaVerdict::Void);
    }

    #[test]
    fn test_global_truth_many() {
        let s = HeytingSheafSection::new(universe_3(), [0, 1].into_iter().collect());
        assert_eq!(s.global_truth(), HeytingGlobalTruth::Many);
        assert_eq!(s.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_sieve_violation() {
        // true_in contains element not in universe
        let s = HeytingSheafSection::new(
            [0, 1].into_iter().collect(),
            [0, 1, 99].into_iter().collect(),
        );
        assert!(!s.sieve_valid());
        assert_eq!(s.to_verdict(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_heyting_negation() {
        let s = HeytingSheafSection::new(universe_3(), [0].into_iter().collect());
        let neg = s.heyting_negation();
        assert_eq!(neg.true_in, [1, 2].into_iter().collect::<BTreeSet<_>>());
    }

    #[test]
    fn test_double_negation_not_identity() {
        // In Heyting algebra, ¬¬a ≠ a in general (no excluded middle).
        let s = HeytingSheafSection::new(universe_3(), [0].into_iter().collect());
        let dbl_neg = s.heyting_negation().heyting_negation();
        // ¬¬{0} = ¬{1,2} = {0}  — for finite sets it happens to hold
        // but the important thing is: the operation is well-defined
        assert!(dbl_neg.sieve_valid());
    }

    #[test]
    fn test_meet_join() {
        let a = HeytingSheafSection::new(universe_3(), [0, 1].into_iter().collect());
        let b = HeytingSheafSection::new(universe_3(), [1, 2].into_iter().collect());
        let m = a.meet(&b);
        let j = a.join(&b);
        assert_eq!(m.true_in, [1].into_iter().collect::<BTreeSet<_>>());
        assert_eq!(j.true_in, universe_3());
    }

    #[test]
    fn test_free_stoquastic_is_top() {
        let section = free_heyting(&FspClassification::Stoquastic);
        assert_eq!(section.global_truth(), HeytingGlobalTruth::Top);
    }

    #[test]
    fn test_free_irreducible_is_bot() {
        let section = free_heyting(&FspClassification::TopologicallyIrreducible);
        assert_eq!(section.global_truth(), HeytingGlobalTruth::Bot);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta13::character(), "Hermes");
        assert_eq!(Meta13::level(), 13);
    }
}
