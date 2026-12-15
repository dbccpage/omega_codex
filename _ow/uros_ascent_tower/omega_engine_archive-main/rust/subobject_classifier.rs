// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__subobject_classifier.rs bytes=2709 sha256=cc11d3b977430a1b071cad4fcdbd9e3082bb130e8d8c92824e8b40d0aee92bd3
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__subobject_classifier.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__presheaf__subobject_classifier.rs bytes=1618 sha256=6762e0cc4740cef73aaf0dd9807bb5cad67a57bc3d093b2ab688ef7dcde22bef
//! Presheaf subobject classifier.
//!
//! Concrete Ω for finite presheaf/topos semantics.
//! Algebraic only: MUST NOT be used for descent, search, rewards, or acceptance.

use crate::obstruction_engine::algebra::presheaf::{CategoricalSieve, FiniteCategoryPresentation};

use crate::obstruction_engine::types::category::Obj;

/// Concrete Ω in a presheaf category:
/// Ω(A) = collection of sieves on A.
pub struct PresheafSubobjectClassifier<'a> {
    pub cat: &'a FiniteCategoryPresentation,
}

impl<'a> PresheafSubobjectClassifier<'a> {
    pub fn new(cat: &'a FiniteCategoryPresentation) -> Self {
        Self { cat }
    }

    /// Truth values at stage/object A.
    ///
    /// In the full presheaf topos, Ω(A) is all sieves on A.
    /// This finite implementation currently exposes at least ⊥ and ⊤.
    pub fn omega_at(&self, object: &Obj) -> Vec<CategoricalSieve> {
        vec![self.bot_sieve(object), self.top_sieve(object)]
    }

    /// ⊤ at A: maximal sieve on A.
    pub fn top_sieve(&self, object: &Obj) -> CategoricalSieve {
        CategoricalSieve::maximal(self.cat, object)
    }

    /// ⊥ at A: empty sieve on A.
    pub fn bot_sieve(&self, object: &Obj) -> CategoricalSieve {
        CategoricalSieve::empty(object.id)
    }

    /// Pull back a truth value/sieve along a morphism.
    pub fn pullback_truth(
        &self,
        morphism: &crate::obstruction_engine::types::category::Mor,
        sieve: &CategoricalSieve,
    ) -> Option<CategoricalSieve> {
        CategoricalSieve::pullback(self.cat, morphism, sieve)
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__presheaf__subobject_classifier.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l245__subobject_classifier.rs bytes=747 sha256=d16054286aeded201a8c7c831b69216eff1e191674e70c08bec27207b6167e52
//! # L245 — Subobject Classifier — Ω in a topos
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Subobject Classifier — Ω in a topos — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L245Core {
    pub name: String,
}

impl L245Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l245_exists() {
        let core = L245Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l245__subobject_classifier.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__subobject_classifier.rs bytes=457 sha256=a420a59a0ffe91ccd82a1655c42b375fa83301589945a11b7cd5e1f8210468e9

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L245Core {
    pub name: String,
}

impl L245Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l245_exists() {
        let core = L245Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__subobject_classifier.rs
