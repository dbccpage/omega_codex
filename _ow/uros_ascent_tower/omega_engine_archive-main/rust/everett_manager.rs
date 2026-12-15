use crate::obstruction_engine::diagnostics::tombstone_registry::TombstoneRegistry;
use crate::obstruction_engine::policies::branch_rewind_policy::{
    BacktrackState, BranchRewindPolicy, RejectionRecord, RejectionSource,
};
use crate::obstruction_engine::policies::coherence_policy::CoherencePolicy;
use crate::obstruction_engine::solvers::solver_semantic_sat::{SemanticRejection, SemanticSatGate};
use crate::obstruction_engine::types::coherence_structures::{
    GenerationContext, StructuralCandidate, TypeSystem,
};
use crate::obstruction_engine::types::coherence_world::World;
use crate::obstruction_engine::types::everett_dag_state::EverettNodeId;
use std::collections::HashMap;

pub struct EverettManager {
    pub worlds: HashMap<EverettNodeId, World>,
    pub tombstone_registry: TombstoneRegistry,
}

impl EverettManager {
    pub fn new(max_tombstones: usize) -> Self {
        Self {
            worlds: HashMap::new(),
            tombstone_registry: TombstoneRegistry::new(max_tombstones),
        }
    }

    pub fn register_world(&mut self, world: World) -> EverettNodeId {
        let id = world.id.clone();
        self.worlds.insert(id.clone(), world);
        id
    }

    pub fn unregister_world(&mut self, id: &EverettNodeId) {
        self.worlds.remove(id);
    }

    pub fn spawn_candidate(
        &mut self,
        candidate: StructuralCandidate,
        ctx: &GenerationContext,
        type_system: Option<&dyn TypeSystem>,
    ) -> Option<EverettNodeId> {
        // Tombstone check
        if let Some(reason) = self.tombstone_registry.is_doomed(&candidate) {
            tracing::warn!("Everett branch doomed by TombstoneRegistry: {:?}", reason);
            return None;
        }

        // Semantic Gate
        match SemanticSatGate::explain_semantics(&candidate, ctx, type_system) {
            Ok(()) => {
                let world = World::new(candidate, ctx.clone());
                let id = self.register_world(world);
                tracing::info!("Everett branch spawned: world_id={}", id.0);
                Some(id)
            }
            Err(reason) => {
                tracing::warn!(
                    candidate = %candidate.summary(),
                    rejection_reason = ?reason,
                    "Everett branch REJECTED by SemanticSatGate"
                );

                // Semantic rejection record
                let record = RejectionRecord {
                    world_id: None,
                    candidate: candidate.summary(),
                    source: RejectionSource::Semantic,
                    reason,
                    timestamp: std::time::SystemTime::now(),
                    call_stack: vec![],
                };
                self.reject_and_rewind(record);

                None
            }
        }
    }

    pub fn get_siblings(&self, _parent_id: &EverettNodeId) -> Vec<EverettNodeId> {
        // Stub: currently doesn't track parent-child relationships fully
        vec![]
    }

    pub fn fork_child(
        &mut self,
        parent_id: EverettNodeId,
        candidate: StructuralCandidate,
        ctx: &GenerationContext,
        policy: &CoherencePolicy,
    ) -> Option<EverettNodeId> {
        let siblings = self.get_siblings(&parent_id);
        let new_world = World::preview(&candidate, ctx);

        let sibling_refs: Vec<&World> = siblings
            .iter()
            .filter_map(|id| self.worlds.get(id))
            .collect();

        if let Err(violation) = policy.allows_sibling(&new_world, &sibling_refs, ctx) {
            tracing::warn!(
                parent_world = %parent_id.0,
                violation = ?violation,
                "Cross-world coherence violation — branch blocked"
            );
            return None;
        }

        if !SemanticSatGate::check_semantics_valid(&candidate, ctx, None) {
            return None;
        }

        self.spawn_candidate(candidate, ctx, None)
    }
}

impl BranchRewindPolicy for EverettManager {
    fn reject_and_rewind(&mut self, record: RejectionRecord) -> BacktrackState {
        if let Some(world_id) = &record.world_id {
            self.unregister_world(world_id);
            tracing::debug!("Collapsed world: {}", world_id.0);
        }

        // We use dummy candidate conversion to register the reason
        let dummy_term =
            crate::obstruction_engine::types::coherence_structures::Term::unbound(&record.candidate);
        let dummy_cand = StructuralCandidate::Term(dummy_term);
        self.tombstone_registry
            .register_tombstone(&dummy_cand, record.reason.clone());

        match &record.reason {
            SemanticRejection::ZombieTerm | SemanticRejection::UninhabitedPath => {
                BacktrackState::Redirected {
                    new_focus: "connected_terms".to_string(),
                }
            }
            SemanticRejection::DimensionOverflow => BacktrackState::Rewound { to_depth: 1 },
            SemanticRejection::TypeInferenceFailed => BacktrackState::Halted {
                cause: record.reason,
            },
            _ => BacktrackState::Rewound { to_depth: 1 },
        }
    }
}
