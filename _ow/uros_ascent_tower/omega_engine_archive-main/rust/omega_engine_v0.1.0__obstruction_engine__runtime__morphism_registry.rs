use std::any::TypeId;

pub struct MorphismRecord {
    pub id: String,
    pub name: String,
    pub source_type: TypeId,
    pub target_type: TypeId,
    pub source_name: &'static str,
    pub target_name: &'static str,
}

pub struct MorphismRegistry {
    pub morphisms: Vec<MorphismRecord>,
}

impl MorphismRegistry {
    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    pub fn find_by_source_id(&self, _tid: TypeId) -> Vec<&MorphismRecord> {
        vec![] // Stub
    }

    pub fn find_by_target_id(&self, _tid: TypeId) -> Vec<&MorphismRecord> {
        vec![] // Stub
    }
}
