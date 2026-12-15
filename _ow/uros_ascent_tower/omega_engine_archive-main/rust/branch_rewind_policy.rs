use crate::obstruction_engine::solvers::solver_semantic_sat::SemanticRejection;
use crate::obstruction_engine::types::everett_dag_state::EverettNodeId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RejectionSource {
    Phi1,
    Gamma2,
    Xi,
    Phase,
    Boundary,
    Semantic,
    Parser,
    OperatorConstraint,
}

#[derive(Debug, Clone)]
pub struct RejectionRecord {
    pub world_id: Option<EverettNodeId>,
    pub candidate: String,
    pub source: RejectionSource,
    pub reason: SemanticRejection,
    pub timestamp: std::time::SystemTime,
    pub call_stack: Vec<String>,
}

pub trait BranchRewindPolicy {
    fn reject_and_rewind(&mut self, record: RejectionRecord) -> BacktrackState;
}

#[derive(Debug, Clone)]
pub enum BacktrackState {
    Rewound { to_depth: usize },
    Redirected { new_focus: String },
    Halted { cause: SemanticRejection },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semantic_rejection_preserves_provenance() {
        let record = RejectionRecord {
            world_id: Some(EverettNodeId::from("test_world")),
            candidate: "Path(Zombie → Zombie)".to_string(),
            source: RejectionSource::Semantic,
            reason: SemanticRejection::ZombieTerm,
            timestamp: std::time::SystemTime::now(),
            call_stack: vec!["gate_check".to_string(), "spawn_candidate".to_string()],
        };

        assert_eq!(record.source, RejectionSource::Semantic);
        assert_eq!(record.reason, SemanticRejection::ZombieTerm);
        assert_eq!(record.call_stack.len(), 2);
        assert_eq!(record.candidate, "Path(Zombie → Zombie)");
    }
}
