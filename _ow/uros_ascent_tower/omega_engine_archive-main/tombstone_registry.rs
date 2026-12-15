use crate::obstruction_engine::solvers::solver_semantic_sat::SemanticRejection;
use crate::obstruction_engine::types::coherence_structures::StructuralCandidate;
use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct StructuralFingerprint {
    pub hash: u64,
    pub shape: String,
}

impl StructuralFingerprint {
    pub fn of(candidate: &StructuralCandidate) -> Self {
        let mut hasher = DefaultHasher::new();
        candidate.summary().hash(&mut hasher); // Use summary as a proxy for hashing for now
        Self {
            hash: hasher.finish(),
            shape: candidate.shape_signature(),
        }
    }
}

pub struct TombstoneRegistry {
    tombstones: HashMap<StructuralFingerprint, Vec<SemanticRejection>>,
    max_entries: usize,
}

impl TombstoneRegistry {
    pub fn new(max_entries: usize) -> Self {
        Self {
            tombstones: HashMap::with_capacity(max_entries),
            max_entries,
        }
    }

    pub fn is_doomed(&self, candidate: &StructuralCandidate) -> Option<&SemanticRejection> {
        let fp = StructuralFingerprint::of(candidate);
        self.tombstones.get(&fp).and_then(|reasons| reasons.first())
    }

    pub fn register_tombstone(
        &mut self,
        candidate: &StructuralCandidate,
        reason: SemanticRejection,
    ) {
        let fp = StructuralFingerprint::of(candidate);
        if self.tombstones.len() >= self.max_entries {
            // Simple eviction of arbitrary element
            if let Some(k) = self.tombstones.keys().next().cloned() {
                self.tombstones.remove(&k);
            }
        }
        self.tombstones
            .entry(fp)
            .or_insert_with(Vec::new)
            .push(reason);
    }
}
