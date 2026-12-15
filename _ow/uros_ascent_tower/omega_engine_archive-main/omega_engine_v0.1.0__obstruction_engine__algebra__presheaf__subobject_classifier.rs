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
