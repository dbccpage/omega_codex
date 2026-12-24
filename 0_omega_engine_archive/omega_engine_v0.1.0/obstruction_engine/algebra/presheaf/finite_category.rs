use crate::obstruction_engine::types::category::{Mor, MorId, Obj, ObjId};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FiniteCategoryPresentation {
    pub objects: Vec<Obj>,
    pub morphisms: Vec<Mor>,
    pub id_of: BTreeMap<ObjId, MorId>,
    pub compose: BTreeMap<(MorId, MorId), MorId>,
}

impl FiniteCategoryPresentation {
    pub fn morphisms(&self) -> &[Mor] {
        &self.morphisms
    }

    pub fn compose_map(&self) -> &BTreeMap<(MorId, MorId), MorId> {
        &self.compose
    }
}

pub fn find_morphism(cat: &FiniteCategoryPresentation, uuid: u128) -> Option<Mor> {
    cat.morphisms()
        .iter()
        .find(|mor| mor.uuid.0 == uuid)
        .copied()
}

pub fn compose2(cat: &FiniteCategoryPresentation, first: &Mor, second: &Mor) -> Option<Mor> {
    if first.tgt != second.src {
        return None;
    }
    let composed_uuid = *cat.compose_map().get(&(first.uuid, second.uuid))?;
    find_morphism(cat, composed_uuid.0)
}
