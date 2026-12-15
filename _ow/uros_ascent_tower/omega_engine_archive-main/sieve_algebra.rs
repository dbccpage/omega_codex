use crate::obstruction_engine::algebra::category_theory::heyting::{HeytingAlgebra, Lattice};
use crate::obstruction_engine::algebra::presheaf::finite_category::{
    compose2, FiniteCategoryPresentation,
};
use crate::obstruction_engine::algebra::presheaf::sieve::CategoricalSieve;

use crate::obstruction_engine::types::category::Obj;

pub trait AlgebraicStructure {}

/// WARNING:
/// This module is algebraic only.
/// MUST NOT be used for:
/// - candidate ranking
/// - acceptance decisions
/// - search heuristics
///
/// Allowed usage:
/// - structural reasoning
/// - diagnostics
/// - invariant construction
#[derive(Clone)]
pub struct SieveAlgebra<'a> {
    pub cat: &'a FiniteCategoryPresentation,
    pub object: Obj,
    pub sieve: CategoricalSieve,
}

impl<'a> AlgebraicStructure for SieveAlgebra<'a> {}

impl<'a> SieveAlgebra<'a> {
    pub fn new(cat: &'a FiniteCategoryPresentation, object: Obj, sieve: CategoricalSieve) -> Self {
        debug_assert_eq!(sieve.target, object.id);
        Self { cat, object, sieve }
    }

    pub fn implies_sieve(
        source: &CategoricalSieve,
        target: &CategoricalSieve,
        cat: &FiniteCategoryPresentation,
    ) -> CategoricalSieve {
        if source.target != target.target {
            return CategoricalSieve::empty(source.target);
        }

        let morphisms = cat
            .morphisms()
            .iter()
            .filter(|mor| mor.tgt == source.target)
            .filter(|mor| {
                cat.morphisms()
                    .iter()
                    .filter(|g| g.tgt == mor.src)
                    .filter_map(|g| compose2(cat, g, mor))
                    .all(|composed| {
                        !source.morphisms.contains(&composed.uuid.0)
                            || target.morphisms.contains(&composed.uuid.0)
                    })
            })
            .map(|mor| mor.uuid.0)
            .collect();

        CategoricalSieve::from_morphisms(cat, source.target, morphisms)
    }
}

impl<'a> PartialEq for SieveAlgebra<'a> {
    fn eq(&self, other: &Self) -> bool {
        self.sieve == other.sieve
    }
}

impl<'a> Eq for SieveAlgebra<'a> {}

impl<'a> PartialOrd for SieveAlgebra<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        if self.object != other.object {
            return None;
        }
        if self.sieve.morphisms == other.sieve.morphisms {
            Some(std::cmp::Ordering::Equal)
        } else if self.sieve.morphisms.is_subset(&other.sieve.morphisms) {
            Some(std::cmp::Ordering::Less)
        } else if other.sieve.morphisms.is_subset(&self.sieve.morphisms) {
            Some(std::cmp::Ordering::Greater)
        } else {
            None
        }
    }
}

impl<'a> Lattice for SieveAlgebra<'a> {
    fn meet(&self, other: &Self) -> Self {
        let sieve = self
            .sieve
            .meet(&other.sieve)
            .unwrap_or_else(|| CategoricalSieve::empty(self.object.id));
        Self::new(self.cat, self.object, sieve)
    }

    fn join(&self, other: &Self) -> Self {
        let sieve = self
            .sieve
            .join_with_closure(&other.sieve, self.cat)
            .unwrap_or_else(|| CategoricalSieve::empty(self.object.id));
        Self::new(self.cat, self.object, sieve)
    }
}

impl<'a> HeytingAlgebra for SieveAlgebra<'a> {
    fn top() -> Self {
        unreachable!("construct SieveAlgebra with an explicit category and object")
    }

    fn bot() -> Self {
        unreachable!("construct SieveAlgebra with an explicit category and object")
    }

    fn implies(&self, other: &Self) -> Self {
        let sieve = Self::implies_sieve(&self.sieve, &other.sieve, self.cat);
        Self::new(self.cat, self.object, sieve)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::category::{Mor, MorId, ObjId};

    fn arrow2() -> (FiniteCategoryPresentation, Obj, Obj, Mor) {
        let a = Obj { id: ObjId(1) };
        let b = Obj { id: ObjId(2) };
        let id_a = Mor {
            uuid: MorId(11),
            src: a.id,
            tgt: a.id,
        };
        let id_b = Mor {
            uuid: MorId(22),
            src: b.id,
            tgt: b.id,
        };
        let f = Mor {
            uuid: MorId(33),
            src: a.id,
            tgt: b.id,
        };
        let mut cat = FiniteCategoryPresentation::default();
        cat.objects.extend([a, b]);
        cat.morphisms.extend([id_a, id_b, f]);
        cat.id_of.insert(a.id, id_a.uuid);
        cat.id_of.insert(b.id, id_b.uuid);
        cat.compose.insert((id_a.uuid, f.uuid), f.uuid);
        cat.compose.insert((f.uuid, id_b.uuid), f.uuid);
        cat.compose.insert((id_a.uuid, id_a.uuid), id_a.uuid);
        cat.compose.insert((id_b.uuid, id_b.uuid), id_b.uuid);
        (cat, a, b, f)
    }

    #[test]
    fn maximal_sieve_tracks_target_morphisms() {
        let (cat, _a, b, _f) = arrow2();
        let sieve = CategoricalSieve::maximal(&cat, &b);
        assert!(sieve.morphisms.contains(&22));
        assert!(sieve.morphisms.contains(&33));
    }

    #[test]
    fn pullback_of_maximal_sieve_contains_identity() {
        let (cat, _a, b, f) = arrow2();
        let maximal_b = CategoricalSieve::maximal(&cat, &b);
        let pulled = CategoricalSieve::pullback(&cat, &f, &maximal_b).unwrap();
        assert!(pulled.morphisms.contains(&11));
    }
}
