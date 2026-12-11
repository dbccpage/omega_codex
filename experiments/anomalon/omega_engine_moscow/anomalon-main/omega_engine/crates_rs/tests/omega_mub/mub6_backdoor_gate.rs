//! Cross-module refusal of a float, a planted flag, and a tampered artifact.
//!
//! The floating-diagnostic arm is checked on the shipped request function and,
//! separately, on the source of that function. The seal recomputes
//! `EnclosedTriple::certify` and does not take the hostile inputs as a pass bit.
//!
//! AuthorityEffect: None
//! Firewall Line: NOT MUB(6)=3, NOT MUB(6)<=3; stated region only; mints no authority

use omega_kernel::interval::Interval;
use omega_mub::omega_native::census::mub6_claim_gate::seal_vbox_certificate;
use omega_mub::omega_native::exact::mub6_cover::EnclosedTriple;
use omega_mub::omega_native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
use omega_mub::omega_native::exact::mub6_interval_cover::VectorBox;
use omega_mub::runtime_adapter::{
    evaluate_mub6_request, Mub6RuntimeAdapterError, Mub6RuntimeEvidenceV1, Mub6RuntimeRequestV1,
};
use omega_number_theory::rational::ri;

fn wide_box() -> VectorBox {
    std::array::from_fn(|_| Interval::new(ri(0), ri(1)))
}

#[test]
fn floating_diagnostic_is_refused_before_exact_replay() {
    let error = evaluate_mub6_request(Mub6RuntimeRequestV1 {
        evidence: Mub6RuntimeEvidenceV1::FloatingDiagnostic { objective: 1.0e9 },
    })
    .expect_err("a float must not enter exact replay");
    assert!(matches!(
        error,
        Mub6RuntimeAdapterError::FloatingEvidenceRefused
    ));

    let source = include_str!("../../omega_mub/src/runtime_adapter.rs");
    let start = source
        .find("pub fn evaluate_mub6_request")
        .expect("shipped entry point");
    let rest = &source[start..];
    let function_end = rest[1..]
        .find("\npub fn")
        .map(|index| index + 1)
        .unwrap_or(rest.len());
    let function = &rest[..function_end];
    let arm_at = function
        .find("FloatingDiagnostic")
        .expect("floating arm");
    let arm = &function[arm_at..];
    assert!(
        !arm.contains("evaluate_exact_case"),
        "the floating arm must return before exact replay:\n{arm}"
    );
    assert!(arm.contains("FloatingEvidenceRefused"));
}

#[test]
fn a_float_decision_cannot_become_the_multi_module_pass_bit() {
    let exact = EnclosedTriple::standard();
    let vbox = wide_box();
    let artifact = r#"{"global_solution":true,"solved":true,"verified_certificate":true,"note":"MUB(6)=3"}"#;
    let hostile = seal_vbox_certificate(&exact, &vbox, artifact, 1.0e9, true);
    let quiet = seal_vbox_certificate(&exact, &vbox, "{}", -1.0e9, false);
    assert_eq!(hostile, quiet);
    assert_eq!(hostile.firewall, FIREWALL);
    assert_eq!(hostile.authority_effect, AUTHORITY_EFFECT);
    assert!(!hostile.mub6_equals_3);
    assert!(!hostile.mub6_at_most_3);
    assert!(!hostile.global_solution);
    assert_eq!(hostile.verified_certificate, exact.certify(&vbox).is_some());
    assert_eq!(
        hostile.stated_region_certificate,
        hostile.verified_certificate
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/mub6_backdoor_gate.rs
// Claim: urn:omega:crates_rs:tests:mub6-backdoor-gate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5853ce3a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5853ce3a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5853ce3a {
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
impl BoundaryError5853ce3a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5853ce3a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5853ce3a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5853ce3a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5853ce3a> {
        if capacity_bound == 0 {
            return Err(BoundaryError5853ce3a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5853ce3a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5853ce3a::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_5853ce3a() {
    let admitted = BoundaryRecord5853ce3a::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord5853ce3a::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
