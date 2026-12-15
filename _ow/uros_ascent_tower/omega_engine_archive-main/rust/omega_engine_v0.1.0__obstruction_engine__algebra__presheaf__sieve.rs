//! Sieves for finite presheaf semantics.
//!
//! Algebraic only.
//! MUST NOT be used for descent, search, ranking, rewards, or acceptance.

use std::collections::BTreeSet;

use crate::obstruction_engine::algebra::presheaf::finite_category::{
    compose2, find_morphism, FiniteCategoryPresentation,
};
use crate::obstruction_engine::types::category::{Mor, Obj, ObjId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CategoricalSieve {
    pub target: ObjId,
    pub morphisms: BTreeSet<u128>,
}

impl CategoricalSieve {
    pub fn empty(target: ObjId) -> Self {
        Self {
            target,
            morphisms: BTreeSet::new(),
        }
    }

    pub fn maximal(cat: &FiniteCategoryPresentation, target: &Obj) -> Self {
        Self {
            target: target.id,
            morphisms: cat
                .morphisms()
                .iter()
                .filter(|mor| mor.tgt == target.id)
                .map(|mor| mor.uuid.0)
                .collect(),
        }
    }

    pub fn from_morphisms(
        cat: &FiniteCategoryPresentation,
        target: ObjId,
        morphisms: BTreeSet<u128>,
    ) -> Self {
        Self {
            target,
            morphisms: morphisms
                .into_iter()
                .filter_map(|uuid| find_morphism(cat, uuid))
                .filter(|mor| mor.tgt == target)
                .map(|mor| mor.uuid.0)
                .collect(),
        }
        .closure(cat)
    }

    pub fn closure(self, cat: &FiniteCategoryPresentation) -> Self {
        Self {
            target: self.target,
            morphisms: Self::compute_closure(self.morphisms, cat),
        }
    }

    fn compute_closure(
        mut current: BTreeSet<u128>,
        cat: &FiniteCategoryPresentation,
    ) -> BTreeSet<u128> {
        loop {
            let mut changed = false;
            let snapshot: Vec<u128> = current.iter().copied().collect();

            for morphism_uuid in snapshot {
                let Some(morphism) = find_morphism(cat, morphism_uuid) else {
                    continue;
                };

                for composable in cat.morphisms().iter().filter(|g| g.tgt == morphism.src) {
                    if let Some(composed) = compose2(cat, composable, &morphism) {
                        changed |= current.insert(composed.uuid.0);
                    }
                }
            }

            if !changed {
                return current;
            }
        }
    }

    pub fn pullback(
        cat: &FiniteCategoryPresentation,
        f: &Mor,
        sieve: &CategoricalSieve,
    ) -> Option<Self> {
        if f.tgt != sieve.target {
            return None;
        }

        let morphisms = cat
            .morphisms()
            .iter()
            .filter(|g| g.tgt == f.src)
            .filter_map(|g| compose2(cat, g, f).map(|fg| (g.uuid.0, fg.uuid.0)))
            .filter(|(_, composed_uuid)| sieve.morphisms.contains(composed_uuid))
            .map(|(uuid, _)| uuid)
            .collect();

        Some(
            Self {
                target: f.src,
                morphisms,
            }
            .closure(cat),
        )
    }

    pub fn meet(&self, other: &CategoricalSieve) -> Option<Self> {
        if self.target != other.target {
            return None;
        }

        Some(Self {
            target: self.target,
            morphisms: self
                .morphisms
                .intersection(&other.morphisms)
                .copied()
                .collect(),
        })
    }

    pub fn join_with_closure(
        &self,
        other: &CategoricalSieve,
        cat: &FiniteCategoryPresentation,
    ) -> Option<Self> {
        if self.target != other.target {
            return None;
        }

        Some(
            Self {
                target: self.target,
                morphisms: self.morphisms.union(&other.morphisms).copied().collect(),
            }
            .closure(cat),
        )
    }

    pub fn contains(&self, mor: &Mor) -> bool {
        mor.tgt == self.target && self.morphisms.contains(&mor.uuid.0)
    }

    pub fn is_empty(&self) -> bool {
        self.morphisms.is_empty()
    }
}
