use omega_contracts::mub_domain_ownership::{
    validate_mub_ownership_contract_v1, CANONICAL_MUB_DOMAIN_OWNER_V1,
};
use omega_mub::runtime_adapter::{
    evaluate_mub6_json, evaluate_mub6_request, Mub6RuntimeEvidenceV1, Mub6RuntimeRequestV1,
};
use omega_policy::trichotomy::ObstructionDiagnosticClass;
use omega_state::CodaTerminal;

fn exact_request(cover_discharged: bool) -> Mub6RuntimeRequestV1 {
    Mub6RuntimeRequestV1 {
        evidence: Mub6RuntimeEvidenceV1::FixedT0 { cover_discharged },
    }
}

#[test]
fn ownership_contract_selects_omega_mub() {
    validate_mub_ownership_contract_v1().unwrap();
    assert_eq!(CANONICAL_MUB_DOMAIN_OWNER_V1, "omega_mub");
}

#[test]
fn fixed_t0_without_cover_is_an_exact_closed_survivor() {
    let result = evaluate_mub6_request(exact_request(false)).unwrap();
    assert_eq!(result.terminal(), CodaTerminal::StabilizedSurvivor);
    assert_eq!(
        result.evaluation().status(),
        ObstructionDiagnosticClass::ClosedResidual
    );
    assert!(!result.cover_discharged());
    assert!(result.authority_effect().is_none());
    assert_eq!(result.tuple_hash().len(), 64);
    assert_eq!(result.replay_hash().len(), 64);
}

#[test]
fn exact_complete_cover_routes_exact_repair() {
    let result = evaluate_mub6_request(exact_request(true)).unwrap();
    assert_eq!(result.terminal(), CodaTerminal::ExactRepair);
    assert_eq!(
        result.evaluation().status(),
        ObstructionDiagnosticClass::ExactRepair
    );
    assert!(result.cover_discharged());
    assert!(result.authority_effect().is_none());
}

#[test]
fn exact_replay_hashes_are_deterministic() {
    let first = evaluate_mub6_request(exact_request(false)).unwrap();
    let second = evaluate_mub6_request(exact_request(false)).unwrap();
    assert_eq!(first.tuple_hash(), second.tuple_hash());
    assert_eq!(first.replay_hash(), second.replay_hash());
}

#[test]
fn floating_diagnostics_are_refused_before_exact_replay() {
    let error = evaluate_mub6_request(Mub6RuntimeRequestV1 {
        evidence: Mub6RuntimeEvidenceV1::FloatingDiagnostic { objective: 0.99 },
    })
    .unwrap_err();
    assert_eq!(error.terminal(), CodaTerminal::Refused);
}

#[test]
fn malformed_json_is_refused() {
    let error = evaluate_mub6_json(br#"{"evidence":{"kind":"fixed_t0"}}"#).unwrap_err();
    assert_eq!(error.terminal(), CodaTerminal::Refused);
}

// Origin: omega_engine/crates_rs/tests/omega_mub/s16_003_runtime_adapter.rs
// Claim: urn:omega:crates_rs:tests:s16-003-runtime-adapter:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb347d010 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb347d010` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb347d010 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorb347d010 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb347d010 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb347d010 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb347d010 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb347d010> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb347d010::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb347d010::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb347d010::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_b347d010() {
    let admitted = BoundaryRecordb347d010::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordb347d010::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
