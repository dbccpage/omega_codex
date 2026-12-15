// Subobject Classifier — Layer 4 of the algebra tower.
//
// The algebraic signature of Ω, the truth value object in an elementary topos.
// Maps monomorphisms to characteristic morphisms valued in Ω.

use super::category::Category;

// ============================================================================
// SubobjectClassifier
// ============================================================================

/// A subobject classifier for a category C.
///
/// Given a monomorphism m: S ↪ A, the characteristic map
/// χ_m: A → Ω classifies S as χ_m⁻¹(true).
///
/// Laws:
///   1. pullback of true: A → Ω along χ_m recovers S
///   2. uniqueness: χ_m is the unique such map
pub trait SubobjectClassifier {
    type Cat: Category;
    type Omega: Clone + PartialEq + std::fmt::Debug;

    /// The terminal object 1 in C.
    fn terminal() -> <Self::Cat as Category>::Ob;

    /// The "true" morphism: 1 → Ω.
    fn true_mor(&self) -> <Self::Cat as Category>::Mor;

    /// The truth-value object Ω.
    fn omega(&self) -> <Self::Cat as Category>::Ob;

    /// Classify a monomorphism by its characteristic map.
    fn classify(&self, mono: &<Self::Cat as Category>::Mor) -> <Self::Cat as Category>::Mor;
}

#[cfg(test)]
mod tests {
    use super::super::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // In a discrete category, the subobject classifier is trivial:
    // Ω = terminal object, true = id.
    struct TrivialClassifier;

    impl SubobjectClassifier for TrivialClassifier {
        type Cat = DiscreteCategory<i32>;
        type Omega = i32;

        fn terminal() -> i32 {
            0
        }
        fn true_mor(&self) -> DiscreteMor<i32> {
            DiscreteMor { object: 0 }
        }
        fn omega(&self) -> i32 {
            0
        }
        fn classify(&self, mono: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            // In discrete category, every mono maps to the terminal object
            DiscreteMor {
                object: mono.object,
            }
        }
    }

    #[test]
    fn trivial_classifier_true_mor_targets_omega() {
        let sc = TrivialClassifier;
        let t = sc.true_mor();
        assert_eq!(t.object, sc.omega());
    }

    #[test]
    fn trivial_classifier_classify_preserves_object() {
        let sc = TrivialClassifier;
        let mono = DiscreteMor { object: 42 };
        let chi = sc.classify(&mono);
        assert_eq!(chi.object, 42);
    }

    #[test]
    fn trivial_classifier_terminal_is_zero() {
        assert_eq!(<TrivialClassifier as SubobjectClassifier>::terminal(), 0);
    }
}
