use crate::obstruction_engine::types::coherence_structures::{GenerationContext, StructuralCandidate};
use crate::obstruction_engine::types::everett_dag_state::EverettNodeId;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogicalValue {
    True,
    False,
    Unknown,
}

impl LogicalValue {
    pub fn conflicts_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::True, Self::False) | (Self::False, Self::True) => true,
            _ => false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct World {
    pub id: EverettNodeId,
    pub candidate: StructuralCandidate,
    pub assertions: HashMap<String, LogicalValue>,
}

impl World {
    pub fn new(candidate: StructuralCandidate, _ctx: GenerationContext) -> Self {
        let id = EverettNodeId::from(format!("W_{}", uuid::Uuid::new_v4().simple()));
        let assertions = HashMap::new();
        Self {
            id,
            candidate,
            assertions,
        }
    }

    pub fn preview(candidate: &StructuralCandidate, _ctx: &GenerationContext) -> Self {
        let id = EverettNodeId::from("Preview");
        let assertions = HashMap::new();
        Self {
            id,
            candidate: candidate.clone(),
            assertions,
        }
    }

    pub fn extract_logical_assertions(&self) -> &HashMap<String, LogicalValue> {
        &self.assertions
    }
}
