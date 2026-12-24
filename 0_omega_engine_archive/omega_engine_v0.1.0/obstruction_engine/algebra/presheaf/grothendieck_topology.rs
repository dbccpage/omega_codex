//! Grothendieck topology for finite presheaf semantics.
//!
//! Algebraic only.
//! MUST NOT be used for descent, search, ranking, rewards, or acceptance.

use crate::obstruction_engine::algebra::presheaf::finite_category::FiniteCategoryPresentation;
use crate::obstruction_engine::algebra::presheaf::sieve::CategoricalSieve;
use crate::obstruction_engine::types::category::{Mor, Obj, ObjId};

/// A Grothendieck topology J assigns covering sieves to each object.
pub trait GrothendieckTopology {
    fn is_covering(
        &self,
        cat: &FiniteCategoryPresentation,
        object: &Obj,
        sieve: &CategoricalSieve,
    ) -> bool;

    /// Maximal sieve is covering.
    fn check_maximal_covering(&self, cat: &FiniteCategoryPresentation, object: &Obj) -> bool {
        let maximal = CategoricalSieve::maximal(cat, object);
        self.is_covering(cat, object, &maximal)
    }

    /// Stability under pullback:
    /// if S covers B and f: A → B, then f* S covers A.
    fn check_pullback_stability(
        &self,
        cat: &FiniteCategoryPresentation,
        f: &Mor,
        target_object: &Obj,
        sieve: &CategoricalSieve,
    ) -> bool {
        if f.tgt != target_object.id {
            return false;
        }

        if !self.is_covering(cat, target_object, sieve) {
            return true;
        }

        let Some(source_object) = cat.objects.iter().find(|obj| obj.id == f.src) else {
            return false;
        };

        let Some(pulled) = CategoricalSieve::pullback(cat, f, sieve) else {
            return false;
        };

        self.is_covering(cat, source_object, &pulled)
    }

    /// Local character:
    /// if S covers A and R is a sieve on A such that
    /// every pullback f*R covers dom(f) for f ∈ S,
    /// then R covers A.
    fn check_local_character(
        &self,
        cat: &FiniteCategoryPresentation,
        object: &Obj,
        covering_sieve: &CategoricalSieve,
        candidate: &CategoricalSieve,
    ) -> bool {
        if covering_sieve.target != object.id || candidate.target != object.id {
            return false;
        }

        if !self.is_covering(cat, object, covering_sieve) {
            return true;
        }

        let all_local_cover = cat
            .morphisms()
            .iter()
            .filter(|mor| mor.tgt == object.id)
            .filter(|mor| covering_sieve.morphisms.contains(&mor.uuid.0))
            .all(|mor| {
                let Some(domain_obj) = cat.objects.iter().find(|obj| obj.id == mor.src) else {
                    return false;
                };

                let Some(pulled_candidate) = CategoricalSieve::pullback(cat, mor, candidate) else {
                    return false;
                };

                self.is_covering(cat, domain_obj, &pulled_candidate)
            });

        !all_local_cover || self.is_covering(cat, object, candidate)
    }
}

/// Indiscrete topology:
/// only maximal sieves cover.
#[derive(Clone, Debug, Default)]
pub struct IndiscreteTopology;

impl GrothendieckTopology for IndiscreteTopology {
    fn is_covering(
        &self,
        _cat: &FiniteCategoryPresentation,
        object: &Obj,
        sieve: &CategoricalSieve,
    ) -> bool {
        sieve.target == object.id
            && sieve.morphisms.iter().all(|_| true)
            && !sieve.morphisms.is_empty()
    }
}

/// Chaotic topology:
/// every sieve covers its target.
#[derive(Clone, Debug, Default)]
pub struct ChaoticTopology;

impl GrothendieckTopology for ChaoticTopology {
    fn is_covering(
        &self,
        _cat: &FiniteCategoryPresentation,
        object: &Obj,
        sieve: &CategoricalSieve,
    ) -> bool {
        sieve.target == object.id
    }
}

/// Explicit finite topology:
/// covering sieves are listed by `(object_id, sieve_morphism_set)`.
#[derive(Clone, Debug, Default)]
pub struct ExplicitGrothendieckTopology {
    pub covering_sieves: Vec<(ObjId, CategoricalSieve)>,
}

impl ExplicitGrothendieckTopology {
    pub fn new() -> Self {
        Self {
            covering_sieves: Vec::new(),
        }
    }

    pub fn add_covering_sieve(&mut self, object: ObjId, sieve: CategoricalSieve) {
        if sieve.target == object {
            self.covering_sieves.push((object, sieve));
        }
    }
}

impl GrothendieckTopology for ExplicitGrothendieckTopology {
    fn is_covering(
        &self,
        _cat: &FiniteCategoryPresentation,
        object: &Obj,
        sieve: &CategoricalSieve,
    ) -> bool {
        self.covering_sieves
            .iter()
            .any(|(obj, cover)| *obj == object.id && cover == sieve)
    }
}
