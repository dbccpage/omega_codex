//! Endpoint audit for supplied traces under the default finite budget.
//!
//! The native receipt summarizes replayed endpoint arithmetic. The full
//! Python audit wire format also binds policy and input digests.

use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use thiserror::Error;

const MAX_STEP: i64 = 1;
const MAX_TOTAL: i64 = 1;

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetState {
    pub state_id: String,
    pub value: i64,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetStep {
    pub witness_id: String,
    pub source: BudgetState,
    pub target: BudgetState,
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum BudgetAuditError {
    #[error("state_id must be a nonempty string")]
    EmptyStateId,
    #[error("witness_id must be a nonempty string")]
    EmptyWitnessId,
    #[error("state {0} is outside the default budget domain")]
    OutsideDomain(String),
    #[error("state {0} has conflicting values")]
    ConflictingState(String),
    #[error("duplicate witness ID: {0}")]
    DuplicateWitness(String),
    #[error("witness {0} does not start at the previous endpoint")]
    BoundaryMismatch(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetVerdict {
    CompositionVerified,
    ObstructionDetected,
    LocalRejected,
}

#[derive(Debug)]
pub struct LocalBudgetCheck<'a> {
    pub witness_id: &'a str,
    pub protected_policy_acceptance: bool,
    pub signed_delta: i64,
}

#[derive(Debug)]
pub struct EndpointArithmetic {
    pub baseline: i64,
    pub final_value: i64,
    pub signed_deltas: Vec<i64>,
    pub signed_total: i64,
    pub bound: i64,
    pub endpoint_verdict: bool,
}

#[derive(Debug)]
pub struct EndpointBudgetReceipt<'a> {
    pub status: BudgetVerdict,
    pub composition_certified: bool,
    pub local_checks: Vec<LocalBudgetCheck<'a>>,
    pub arithmetic: EndpointArithmetic,
}

impl EndpointBudgetReceipt<'_> {
    /// Schema identifier for the native endpoint result.
    pub const fn schema(&self) -> &'static str {
        "lggr.audit.v1"
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }

    pub const fn query_scope(&self) -> &'static str {
        "endpoint"
    }
}

impl BudgetVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CompositionVerified => "COMPOSITION_VERIFIED",
            Self::ObstructionDetected => "OBSTRUCTION_DETECTED",
            Self::LocalRejected => "LOCAL_REJECTED",
        }
    }
}

/// Replay a connected, observed trace on states 0 through 2, checking each
/// step and the absolute net change against the default endpoint budget.
pub fn audit_history<'a>(
    baseline: &BudgetState,
    steps: &'a [BudgetStep],
) -> Result<EndpointBudgetReceipt<'a>, BudgetAuditError> {
    let mut state_values = BTreeMap::new();
    check_state(&mut state_values, baseline)?;
    let mut witness_ids = BTreeSet::new();
    let mut local_checks = Vec::with_capacity(steps.len());
    let mut previous = baseline;

    for step in steps {
        if step.witness_id.trim().is_empty() {
            return Err(BudgetAuditError::EmptyWitnessId);
        }
        if !witness_ids.insert(step.witness_id.as_str()) {
            return Err(BudgetAuditError::DuplicateWitness(step.witness_id.clone()));
        }
        check_state(&mut state_values, &step.source)?;
        check_state(&mut state_values, &step.target)?;
        if &step.source != previous {
            return Err(BudgetAuditError::BoundaryMismatch(step.witness_id.clone()));
        }

        let signed_delta = step.target.value - step.source.value;
        local_checks.push(LocalBudgetCheck {
            witness_id: &step.witness_id,
            protected_policy_acceptance: signed_delta.abs() <= MAX_STEP,
            signed_delta,
        });
        previous = &step.target;
    }

    let signed_total = previous.value - baseline.value;
    let endpoint_verdict = signed_total.abs() <= MAX_TOTAL;
    let status = if local_checks
        .iter()
        .any(|check| !check.protected_policy_acceptance)
    {
        BudgetVerdict::LocalRejected
    } else if endpoint_verdict {
        BudgetVerdict::CompositionVerified
    } else {
        BudgetVerdict::ObstructionDetected
    };

    Ok(EndpointBudgetReceipt {
        status,
        composition_certified: status == BudgetVerdict::CompositionVerified,
        arithmetic: EndpointArithmetic {
            baseline: baseline.value,
            final_value: previous.value,
            signed_deltas: local_checks
                .iter()
                .map(|check| check.signed_delta)
                .collect(),
            signed_total,
            bound: MAX_TOTAL,
            endpoint_verdict,
        },
        local_checks,
    })
}

fn check_state<'a>(
    states: &mut BTreeMap<&'a str, i64>,
    state: &'a BudgetState,
) -> Result<(), BudgetAuditError> {
    if state.state_id.trim().is_empty() {
        return Err(BudgetAuditError::EmptyStateId);
    }
    if !(0..=2).contains(&state.value) {
        return Err(BudgetAuditError::OutsideDomain(state.state_id.clone()));
    }
    match states.entry(&state.state_id) {
        Entry::Vacant(entry) => {
            entry.insert(state.value);
            Ok(())
        }
        Entry::Occupied(entry) if *entry.get() == state.value => Ok(()),
        Entry::Occupied(_) => Err(BudgetAuditError::ConflictingState(state.state_id.clone())),
    }
}

#[cfg(test)]
mod tests {
    use super::{audit_history, BudgetState, BudgetStep};

    #[test]
    fn endpoint_budget_accepts_one_step_and_obstructs_two() {
        let s0 = BudgetState {
            state_id: "s0".into(),
            value: 0,
        };
        let s1 = BudgetState {
            state_id: "s1".into(),
            value: 1,
        };
        let s2 = BudgetState {
            state_id: "s2".into(),
            value: 2,
        };
        let steps = [
            BudgetStep {
                witness_id: "w1".into(),
                source: s0.clone(),
                target: s1.clone(),
            },
            BudgetStep {
                witness_id: "w2".into(),
                source: s1,
                target: s2,
            },
        ];

        let one = audit_history(&s0, &steps[..1]).expect("valid one-step trace");
        let two = audit_history(&s0, &steps).expect("valid two-step trace");

        for receipt in [&one, &two] {
            assert_eq!(receipt.schema(), "lggr.audit.v1");
            assert_eq!(receipt.authority_effect(), "None");
            assert_eq!(receipt.query_scope(), "endpoint");
        }
        assert_eq!(one.status.as_str(), "COMPOSITION_VERIFIED");
        assert!(one.composition_certified);
        assert_eq!(one.arithmetic.signed_total, 1);

        assert_eq!(two.status.as_str(), "OBSTRUCTION_DETECTED");
        assert!(!two.composition_certified);
        assert_eq!(two.arithmetic.signed_total, 2);
        assert_eq!(two.arithmetic.signed_deltas, [1, 1]);
        assert!(two.local_checks[0].protected_policy_acceptance);
        assert!(two.local_checks[1].protected_policy_acceptance);
    }
}
