//! The computation-context operation contract and its closed registry (CTX-01).
//!
//! An operation declares its owner, effects, budget, idempotency, the Codex
//! claims it relies on and its evidence slots. State ownership: operations own
//! no state; the record store (EXE-02, not yet built) owns persisted state; the
//! host owns the clock, the operator identity and the build attestation.
//! AuthorityEffect: None.

use r#type::context_outcome::ContextOutcome;
use serde::Serialize;
use serde_json::Value;

use super::admission::Envelope;
use super::limits::AcceptedLimits;
use super::observation_cost::{ObservationCostSolve, ObservationCostVerify};
use super::refusal::ContextRefusal;

/// Every context operation, closed. An unknown path is refused, never guessed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperationId {
    ObservationCostSolve,
    ObservationCostVerify,
}

impl OperationId {
    pub const ALL: [OperationId; 2] = [Self::ObservationCostSolve, Self::ObservationCostVerify];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::ObservationCostSolve => "observation-cost/solve",
            Self::ObservationCostVerify => "observation-cost/verify",
        }
    }

    pub fn from_path(rest: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|op| op.as_str() == rest)
    }
}

/// How an operation with external effects recovers after a crash.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Recovery {
    /// Replay feeds back observed effects and never re-sends.
    ReplayObservedEffects,
    /// An open reservation stays charged as unknown until reconciled.
    ReconcileReservation,
}

/// The effects an operation may cause. An operation with external effects
/// cannot be declared without naming its recovery rule:
///
/// ```compile_fail
/// use symbol_game::context::registry::Effects;
/// let _ = Effects::External { effects: &["provider_call"] };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Effects {
    None,
    External {
        effects: &'static [&'static str],
        recovery: Recovery,
    },
}

impl Effects {
    /// `NotNeeded` for a pure operation; otherwise the declared rule.
    pub fn recovery(&self) -> Option<Recovery> {
        match self {
            Self::None => None,
            Self::External { recovery, .. } => Some(*recovery),
        }
    }
}

/// How a repeated request behaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Idempotency {
    /// Identical input bytes give identical outcome bytes.
    PureByInputDigest,
}

/// The finite budget an operation enforces itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    pub max_states: usize,
    pub max_instruments: usize,
    pub max_price_bits: u64,
}

/// What an operation declares about itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OperationDeclaration {
    pub id: OperationId,
    pub owner: &'static str,
    pub effects: Effects,
    pub budget: Budget,
    pub idempotency: Idempotency,
    /// Codex claim ids, pinned by OBL-01.
    pub codex_claims: &'static [&'static str],
    /// Evidence the manifest (EC-16b) will bind; empty slots are owed.
    pub evidence_slots: &'static [&'static str],
}

/// One defined operation: a typed command built only from an admitted tree,
/// a typed result, and a total outcome.
pub trait ContextOperation {
    type Command;
    type Output: Serialize;

    fn declaration() -> OperationDeclaration;
    fn command(envelope: &Envelope<'_>) -> Result<Self::Command, ContextRefusal>;
    /// The exact work the operation will do for this command.
    fn work_units(command: &Self::Command) -> u64;
    /// The normalized identity of the command, if it has one.
    fn instance_sha256(command: &Self::Command) -> Option<String>;
    fn execute(command: &Self::Command, limits: &AcceptedLimits) -> ContextOutcome<Self::Output>;
}

/// One dispatched request.
pub struct Run {
    pub outcome: ContextOutcome<Value>,
    pub instance_sha256: Option<String>,
    pub accepted_limits: Value,
}

fn refused(refusal: ContextRefusal) -> ContextOutcome<Value> {
    ContextOutcome::Refused {
        code: refusal.code.as_str().to_owned(),
        scope: refusal.scope,
    }
}

fn run_operation<O: ContextOperation>(envelope: &Envelope<'_>) -> Run {
    let command = match O::command(envelope) {
        Ok(command) => command,
        Err(r) => {
            return Run {
                outcome: refused(r),
                instance_sha256: None,
                accepted_limits: Value::Null,
            }
        }
    };
    let instance_sha256 = O::instance_sha256(&command);
    let limits = match AcceptedLimits::accept(envelope.limits, O::work_units(&command)) {
        Ok(limits) => limits,
        Err(r) => {
            return Run {
                outcome: refused(r),
                instance_sha256,
                accepted_limits: Value::Null,
            }
        }
    };
    let outcome = match O::execute(&command, &limits) {
        ContextOutcome::Resolved { result } => ContextOutcome::Resolved {
            result: serde_json::to_value(result).unwrap_or(Value::Null),
        },
        ContextOutcome::Residual { residual } => ContextOutcome::Residual { residual },
        ContextOutcome::Refused { code, scope } => ContextOutcome::Refused { code, scope },
        ContextOutcome::Stopped { by, at_step } => ContextOutcome::Stopped { by, at_step },
    };
    Run {
        outcome,
        instance_sha256,
        accepted_limits: limits.to_json(),
    }
}

/// The closed registry.
pub struct Registry;

impl Registry {
    pub fn declaration(id: OperationId) -> OperationDeclaration {
        match id {
            OperationId::ObservationCostSolve => ObservationCostSolve::declaration(),
            OperationId::ObservationCostVerify => ObservationCostVerify::declaration(),
        }
    }

    pub fn run(id: OperationId, envelope: &Envelope<'_>) -> Run {
        match id {
            OperationId::ObservationCostSolve => run_operation::<ObservationCostSolve>(envelope),
            OperationId::ObservationCostVerify => run_operation::<ObservationCostVerify>(envelope),
        }
    }
}
