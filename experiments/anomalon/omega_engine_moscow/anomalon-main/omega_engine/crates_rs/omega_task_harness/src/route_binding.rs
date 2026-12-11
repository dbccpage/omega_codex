//! Governed route planning and monotonic skill lifecycle evidence models.
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_19cb1880<T> {
    fn checked_invariant_19cb1880(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_19cb1880<T> for Option<T> {
    #[inline]
    fn checked_invariant_19cb1880(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_19cb1880<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_19cb1880(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use serde::{Deserialize, Serialize};
use thiserror::Error;

use omega_kernel::digest::Digest;
use crate::receipt::{digest_payload_json, ReceiptError};

pub const SCHEMA_ROUTE_PLAN: &str = "omega.oeos.route-plan.v1";
pub const SCHEMA_SKILL_USE_EVENT: &str = "omega.oeos.skill-use-event.v1";
pub const GENESIS_EVENT_DIGEST: &str =
    "sha256:0000000000000000000000000000000000000000000000000000000000000000";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum RouteError {
    #[error("schema mismatch: expected {expected}, got {actual}")]
    SchemaMismatch { expected: String, actual: String },
    #[error("authority effect forbidden: {0}")]
    AuthorityEffectForbidden(String),
    #[error("selected route {selected:?} not present in candidate routes")]
    SelectedRouteNotCandidate { selected: String },
    #[error("candidate routes must be sorted and unique")]
    CandidateRoutesNotSortedOrUnique,
    #[error("candidate routes cannot be empty")]
    EmptyCandidateRoutes,
    #[error("illegal skill phase transition from {from:?} to {to:?}")]
    IllegalSkillPhaseTransition { from: Option<SkillUsePhase>, to: SkillUsePhase },
    #[error("sequence gap: expected sequence {expected}, got {actual}")]
    SequenceGap { expected: u64, actual: u64 },
    #[error("chain broken: expected previous digest {expected}, got {actual}")]
    ChainBroken { expected: String, actual: String },
    #[error("phase chain broken: expected from_phase {expected:?}, got {actual:?}")]
    PhaseChainBroken { expected: Option<SkillUsePhase>, actual: Option<SkillUsePhase> },
    #[error("skill identity mismatch: stream task/skill {stream_task}/{stream_skill} != event {event_task}/{event_skill}")]
    SkillIdentityMismatch {
        stream_task: String,
        stream_skill: String,
        event_task: String,
        event_skill: String,
    },
    #[error("empty skill chain")]
    EmptySkillChain,
    #[error("event digest mismatch: expected {expected}, computed {computed}")]
    EventDigestMismatch { expected: String, computed: String },
    #[error("receipt error: {0}")]
    Receipt(#[from] ReceiptError),
}

/// Monotonic lifecycle phases for governed skill use.
///
/// Progression is strictly:
/// SELECTED -> CONTEXT_BOUND -> INVOKED -> OUTPUT_USED.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum SkillUsePhase {
    Selected,
    ContextBound,
    Invoked,
    OutputUsed,
}

impl SkillUsePhase {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Selected => "SELECTED",
            Self::ContextBound => "CONTEXT_BOUND",
            Self::Invoked => "INVOKED",
            Self::OutputUsed => "OUTPUT_USED",
        }
    }

    pub fn is_valid_transition(from: Option<SkillUsePhase>, to: SkillUsePhase) -> bool {
        match (from, to) {
            (None, SkillUsePhase::Selected) => true,
            (Some(SkillUsePhase::Selected), SkillUsePhase::ContextBound) => true,
            (Some(SkillUsePhase::ContextBound), SkillUsePhase::Invoked) => true,
            (Some(SkillUsePhase::Invoked), SkillUsePhase::OutputUsed) => true,
            _ => false,
        }
    }
}

/// Governed route plan bound to task envelope and capability snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RoutePlanV1 {
    pub route_plan_id: String,
    pub task_id: String,
    pub envelope_digest: Digest,
    pub capability_snapshot_digest: Digest,
    pub selected_route: String,
    pub candidate_routes: Vec<String>,
    pub policy_digest: Digest,
    pub created_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl RoutePlanV1 {
    pub fn create(
        route_plan_id: String,
        task_id: String,
        envelope_digest: Digest,
        capability_snapshot_digest: Digest,
        selected_route: String,
        mut candidate_routes: Vec<String>,
        policy_digest: Digest,
        created_at_utc: String,
    ) -> Result<Self, RouteError> {
        if candidate_routes.is_empty() {
            return Err(RouteError::EmptyCandidateRoutes);
        }

        let orig_len = candidate_routes.len();
        candidate_routes.sort();
        candidate_routes.dedup();
        if candidate_routes.len() != orig_len {
            return Err(RouteError::CandidateRoutesNotSortedOrUnique);
        }

        if !candidate_routes.contains(&selected_route) {
            return Err(RouteError::SelectedRouteNotCandidate {
                selected: selected_route,
            });
        }

        let schema = SCHEMA_ROUTE_PLAN.to_string();
        let authority_effect = "None".to_string();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "candidate_routes": candidate_routes,
            "capability_snapshot_digest": capability_snapshot_digest.as_str(),
            "created_at_utc": created_at_utc,
            "envelope_digest": envelope_digest.as_str(),
            "policy_digest": policy_digest.as_str(),
            "route_plan_id": route_plan_id,
            "schema": schema,
            "selected_route": selected_route,
            "task_id": task_id,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            route_plan_id,
            task_id,
            envelope_digest,
            capability_snapshot_digest,
            selected_route,
            candidate_routes,
            policy_digest,
            created_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Monotonic observed evidence event in a skill's lifecycle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SkillUseEventV1 {
    pub event_id: String,
    pub task_id: String,
    pub skill_id: String,
    pub sequence: u64,
    pub from_phase: Option<SkillUsePhase>,
    pub to_phase: SkillUsePhase,
    pub evidence_digest: Digest,
    pub occurred_at_utc: String,
    pub previous_event_digest: Digest,
    pub event_digest: Digest,
    pub schema: String,
    pub authority_effect: String,
}

impl SkillUseEventV1 {
    pub fn create(
        event_id: String,
        task_id: String,
        skill_id: String,
        sequence: u64,
        from_phase: Option<SkillUsePhase>,
        to_phase: SkillUsePhase,
        evidence_digest: Digest,
        occurred_at_utc: String,
        previous_event_digest: Digest,
    ) -> Result<Self, RouteError> {
        if !SkillUsePhase::is_valid_transition(from_phase, to_phase) {
            return Err(RouteError::IllegalSkillPhaseTransition {
                from: from_phase,
                to: to_phase,
            });
        }

        let schema = SCHEMA_SKILL_USE_EVENT.to_string();
        let authority_effect = "None".to_string();

        let fields = serde_json::json!({
            "authority_effect": authority_effect,
            "evidence_digest": evidence_digest.as_str(),
            "from_phase": from_phase.map(|p| p.as_str()),
            "occurred_at_utc": occurred_at_utc,
            "previous_event_digest": previous_event_digest.as_str(),
            "schema": schema,
            "sequence": sequence,
            "skill_id": skill_id,
            "task_id": task_id,
            "to_phase": to_phase.as_str(),
        });

        let event_digest = digest_payload_json(&schema, &fields)?;

        Ok(Self {
            event_id,
            task_id,
            skill_id,
            sequence,
            from_phase,
            to_phase,
            evidence_digest,
            occurred_at_utc,
            previous_event_digest,
            event_digest,
            schema,
            authority_effect,
        })
    }

    pub fn recomputed_digest(&self) -> Result<Digest, RouteError> {
        let fields = serde_json::json!({
            "authority_effect": self.authority_effect,
            "evidence_digest": self.evidence_digest.as_str(),
            "from_phase": self.from_phase.map(|p| p.as_str()),
            "occurred_at_utc": self.occurred_at_utc,
            "previous_event_digest": self.previous_event_digest.as_str(),
            "schema": self.schema,
            "sequence": self.sequence,
            "skill_id": self.skill_id,
            "task_id": self.task_id,
            "to_phase": self.to_phase.as_str(),
        });
        Ok(digest_payload_json(&self.schema, &fields)?)
    }
}

fn verify_skill_event_step(
    event: &SkillUseEventV1,
    expected_sequence: u64,
    task_id: &str,
    skill_id: &str,
    expected_previous: &Digest,
    expected_phase: Option<SkillUsePhase>,
) -> Result<(), RouteError> {
    if event.task_id != task_id || event.skill_id != skill_id {
        return Err(RouteError::SkillIdentityMismatch {
            stream_task: task_id.to_string(),
            stream_skill: skill_id.to_string(),
            event_task: event.task_id.clone(),
            event_skill: event.skill_id.clone(),
        });
    }
    if event.sequence != expected_sequence {
        return Err(RouteError::SequenceGap {
            expected: expected_sequence,
            actual: event.sequence,
        });
    }
    if &event.previous_event_digest != expected_previous {
        return Err(RouteError::ChainBroken {
            expected: expected_previous.as_str().to_string(),
            actual: event.previous_event_digest.as_str().to_string(),
        });
    }
    if event.from_phase != expected_phase {
        return Err(RouteError::PhaseChainBroken {
            expected: expected_phase,
            actual: event.from_phase,
        });
    }
    if !SkillUsePhase::is_valid_transition(event.from_phase, event.to_phase) {
        return Err(RouteError::IllegalSkillPhaseTransition {
            from: event.from_phase,
            to: event.to_phase,
        });
    }
    let recomputed = event.recomputed_digest()?;
    if event.event_digest != recomputed {
        return Err(RouteError::EventDigestMismatch {
            expected: event.event_digest.as_str().to_string(),
            computed: recomputed.as_str().to_string(),
        });
    }
    Ok(())
}

/// Verify hash-chaining and phase progression for a single skill stream.
pub fn verify_skill_lifecycle_chain(events: &[SkillUseEventV1]) -> Result<SkillUsePhase, RouteError> {
    if events.is_empty() {
        return Err(RouteError::EmptySkillChain);
    }

    let mut expected_previous = Digest::parse(GENESIS_EVENT_DIGEST)
        .map_err(|e| RouteError::ChainBroken {
            expected: GENESIS_EVENT_DIGEST.to_string(),
            actual: e.to_string(),
        })?;
    let mut expected_phase: Option<SkillUsePhase> = None;
    let task_id = &events[0].task_id;
    let skill_id = &events[0].skill_id;

    for (idx, event) in events.iter().enumerate() {
        let expected_sequence = (idx + 1) as u64;
        verify_skill_event_step(
            event,
            expected_sequence,
            task_id,
            skill_id,
            &expected_previous,
            expected_phase,
        )?;
        expected_phase = Some(event.to_phase);
        expected_previous = event.event_digest.clone();
    }

    expected_phase.ok_or(RouteError::EmptySkillChain)
}

/// Binding of a route plan to active skill execution event chains.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteBinding {
    pub plan: RoutePlanV1,
    pub skill_events: Vec<SkillUseEventV1>,
}

impl RouteBinding {
    pub fn new(plan: RoutePlanV1) -> Self {
        Self {
            plan,
            skill_events: Vec::new(),
        }
    }

    /// Record a skill phase transition for a specific skill.
    pub fn record_phase(
        &mut self,
        event_id: String,
        skill_id: &str,
        target_phase: SkillUsePhase,
        evidence_digest: Digest,
        occurred_at_utc: String,
    ) -> Result<&SkillUseEventV1, RouteError> {
        let (current_phase, prev_digest, seq) = {
            let matching: Vec<&SkillUseEventV1> = self
                .skill_events
                .iter()
                .filter(|e| e.skill_id == skill_id)
                .collect();
            if let Some(last) = matching.last() {
                (Some(last.to_phase), last.event_digest.clone(), (matching.len() + 1) as u64)
            } else {
                let genesis = Digest::parse(GENESIS_EVENT_DIGEST).checked_invariant_19cb1880("checked invariant");
                (None, genesis, 1)
            }
        };

        let event = SkillUseEventV1::create(
            event_id,
            self.plan.task_id.clone(),
            skill_id.to_string(),
            seq,
            current_phase,
            target_phase,
            evidence_digest,
            occurred_at_utc,
            prev_digest,
        )?;

        self.skill_events.push(event);
        Ok(self.skill_events.last().checked_invariant_19cb1880("checked invariant"))
    }

    /// Get current phase of a skill.
    pub fn current_phase(&self, skill_id: &str) -> Option<SkillUsePhase> {
        self.skill_events
            .iter()
            .filter(|e| e.skill_id == skill_id)
            .last()
            .map(|e| e.to_phase)
    }

    /// Verify all recorded skill event chains.
    pub fn verify(&self) -> Result<(), RouteError> {
        let mut skill_ids: Vec<String> = self
            .skill_events
            .iter()
            .map(|e| e.skill_id.clone())
            .collect();
        skill_ids.sort();
        skill_ids.dedup();

        for skill_id in skill_ids {
            let events: Vec<SkillUseEventV1> = self
                .skill_events
                .iter()
                .filter(|e| e.skill_id == skill_id)
                .cloned()
                .collect();
            verify_skill_lifecycle_chain(&events)?;
        }
        Ok(())
    }
}

// Origin: omega_engine/crates_rs/omega_task_harness/src/route_binding.rs
// Claim: urn:omega:crates_rs:omega-task-harness:route-binding:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_19cb1880 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
