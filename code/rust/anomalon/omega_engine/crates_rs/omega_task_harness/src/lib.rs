//! OEOS task harness, moved out of omega_kernel unchanged: the task state
//! machine, harness run receipts, route binding and arena records.

pub mod arena;
pub mod harness_event_v1;
pub mod receipt;
pub mod route_binding;
pub mod task_machine;

pub use arena::{
    is_valid_human_urn, AdmittedPolicyV1, ArenaError, ArenaLifecycle, CompetitorSpecV1,
    CorpusManifestV1, RoutingPolicyProposalV1, ScorecardV1, TrialReceiptV1,
};
pub use receipt::{
    canonical_json, digest_payload, digest_payload_json, HarnessRunReceiptV1, Receipt,
    ReceiptError, TaskTerminalPayload,
};
pub use route_binding::{
    verify_skill_lifecycle_chain, RouteBinding, RouteError, RoutePlanV1, SkillUseEventV1,
    SkillUsePhase, GENESIS_EVENT_DIGEST,
};
pub use task_machine::{
    is_terminal_task_state, is_valid_task_transition, verify_event_chain, ActionLimitsV1,
    Admitted, CapabilityFacetV1, CapabilityRecordV1, CapabilitySnapshotV1,
    EncryptedArtifactRefV1, Executing, FacetState, HarnessEventV1, Submitted, TaskEnvelopeV1,
    TaskError, TaskMachine, TaskState, TerminalDisposition, Terminalized,
};

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TaskPathError {
    Length,
    Start,
    Step { index: usize },
    Terminal { index: usize },
}

// Origin: omega_engine/crates_rs/omega_task_harness/src/lib.rs
// Claim: urn:omega:crates_rs:omega-task-harness:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TaskPathError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TaskPathError {}

/// A task path that starts at SUBMITTED, follows the harness transition table, and ends at one terminal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskPathWitness {
    steps: usize,
}

impl TaskPathWitness {
    fn verify_step_at(states: &[&str], index: usize) -> Result<(), TaskPathError> {
        let state = *states.get(index).ok_or(TaskPathError::Length)?;
        let terminal = is_terminal_task_state(state);
        let next_index = index.checked_add(1).ok_or(TaskPathError::Length)?;
        if terminal != (next_index == states.len()) {
            return Err(TaskPathError::Terminal { index });
        }
        if next_index < states.len() {
            let next = *states.get(next_index).ok_or(TaskPathError::Length)?;
            if !is_valid_task_transition(state, next) {
                return Err(TaskPathError::Step { index });
            }
        }
        Ok(())
    }

    pub fn try_new(states: &[&str]) -> Result<Self, TaskPathError> {
        if states.is_empty() || states.len() > 8 {
            return Err(TaskPathError::Length);
        }
        let first = *states.first().ok_or(TaskPathError::Length)?;
        if first != "SUBMITTED" {
            return Err(TaskPathError::Start);
        }
        for index in 0..states.len() {
            Self::verify_step_at(states, index)?;
        }
        Ok(Self { steps: states.len() })
    }

    pub fn steps(&self) -> usize { self.steps }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod task_path_tests {
    use super::*;

    #[test]
    fn a_completed_path_is_admitted() {
        let path = TaskPathWitness::try_new(&["SUBMITTED", "ADMITTED", "EXECUTING", "COMPLETED"]);
        assert!(matches!(path, Ok(ref path) if path.steps() == 4));
    }

    #[test]
    fn a_skip_from_submitted_to_completed_is_refused() {
        let path = TaskPathWitness::try_new(&["SUBMITTED", "COMPLETED"]);
        assert!(matches!(path, Err(TaskPathError::Step { index: 0 }) | Err(TaskPathError::Terminal { .. })));
    }
}
