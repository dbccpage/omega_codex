//! Existing host seam for the bounded WDP application certificate checker.
use wdp::application_kernel::{check_certificate, model_digest};
use serde_json::{json, Value};
pub fn execute(payload: &Value) -> Result<Value, String> {
    let fields = payload.as_object().ok_or("WDP_KERNEL_REQUEST_INVALID")?;
    if fields.len() != 2 || !fields.contains_key("model") || !fields.contains_key("certificate") {
        return Err("WDP_KERNEL_REQUEST_INVALID".into());
    }
    let model = &fields["model"];
    let certificate = &fields["certificate"];
    Ok(
        json!({"checker_profile":"wdp-finite-belief-model-v1/native-replay-v1",
  "checker_source_sha256":wdp::types::sha256_digest(include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"),"/../wdp/src/application_kernel.rs"))),
  "model_digest":model_digest(model)?,"certificate_digest":model_digest(certificate)?,
  "check":check_certificate(model,certificate),"authority_effect":"None"}),
    )
}

// Origin: omega_engine/crates_rs/symbol_game/src/wdp_kernel.rs
// Claim: urn:omega:crates_rs:omega-symbol-game:wdp-kernel:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordeb5eb1e1 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordeb5eb1e1` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErroreb5eb1e1 {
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
impl BoundaryErroreb5eb1e1 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErroreb5eb1e1 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErroreb5eb1e1 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordeb5eb1e1 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErroreb5eb1e1> {
        if capacity_bound == 0 {
            return Err(BoundaryErroreb5eb1e1::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErroreb5eb1e1::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErroreb5eb1e1::ExceedsCapacity {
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

#[cfg(test)]
mod l4_boundary_tests_eb5eb1e1 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordeb5eb1e1::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordeb5eb1e1::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordeb5eb1e1::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordeb5eb1e1::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordeb5eb1e1::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErroreb5eb1e1::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErroreb5eb1e1::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}

#[cfg(test)]
mod wdp_certificate_check_tests {
    //! Characterization tests for the `wdp_certificate_check` host action
    //! (ticket ANOM-INT-040). The pilot arena and its WIN_OPTIMAL certificate
    //! are the retained public fixtures of
    //! `omega_engine_applications/wdp_products/kernel/adapter.py`.
    use super::execute;
    use wdp::application_kernel::model_digest;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};

    const PILOT_ARENA_JSON: &str = r#"{"actions":["issue_receipt","manual_audit","repair_provenance","run_g5_gate"],"assumptions":["A1","A2","A4","A5","A6"],"authorization":{"effect":"None"},"costs":[{"action":"manual_audit","belief":["draft"],"cost":"5"},{"action":"run_g5_gate","belief":["draft"],"cost":"1"},{"action":"issue_receipt","belief":["gated"],"cost":"1"},{"action":"repair_provenance","belief":["rejected"],"cost":"1"}],"emissions":{"issue_receipt":"emit_verified_claim"},"enabled":{"draft":["manual_audit","run_g5_gate"],"gated":["issue_receipt"],"rejected":["repair_provenance"],"verified":[]},"initial":["draft"],"reports":[{"action":"repair_provenance","observation":"gated","state":"gated"},{"action":"run_g5_gate","observation":"gated","state":"gated"},{"action":"run_g5_gate","observation":"rejected","state":"rejected"},{"action":"issue_receipt","observation":"verified","state":"verified"},{"action":"manual_audit","observation":"verified","state":"verified"}],"resolutions":["emit_verified_claim"],"schema":"wdp-finite-belief-model-v1","states":["draft","gated","rejected","verified"],"targets":[["verified"]],"task_id":"pilot-g5-provenance-repair-loop","transitions":[{"action":"manual_audit","state":"draft","successors":["verified"]},{"action":"run_g5_gate","state":"draft","successors":["gated","rejected"]},{"action":"issue_receipt","state":"gated","successors":["verified"]},{"action":"repair_provenance","state":"rejected","successors":["gated"]}],"valid_resolutions":{"draft":[],"gated":["emit_verified_claim"],"rejected":[],"verified":["emit_verified_claim"]}}"#;

    fn arena() -> Value {
        serde_json::from_str(PILOT_ARENA_JSON).expect("pilot arena fixture parses")
    }

    fn pilot_certificate(model: &Value) -> Value {
        json!({
            "schema": "wdp-progress-certificate-v1",
            "kind": "WIN_OPTIMAL",
            "model_digest": model_digest(model).expect("model digest"),
            "task_id": "pilot-g5-provenance-repair-loop",
            "assumptions": ["A1", "A2", "A4", "A5", "A6"],
            "authorization": {"effect": "None"},
            "initial": ["draft"],
            "winning": [["draft"], ["gated"], ["rejected"], ["verified"]],
            "losing": [],
            "stalled": [],
            "closure": [],
            "strategy": [
                {"belief": ["draft"], "action": "run_g5_gate"},
                {"belief": ["gated"], "action": "issue_receipt"},
                {"belief": ["rejected"], "action": "repair_provenance"}
            ],
            "ranks": [
                {"belief": ["draft"], "rank": 3},
                {"belief": ["gated"], "rank": 1},
                {"belief": ["rejected"], "rank": 2},
                {"belief": ["verified"], "rank": 0}
            ],
            "values": [
                {"belief": ["draft"], "value": "3"},
                {"belief": ["gated"], "value": "1"},
                {"belief": ["rejected"], "value": "2"},
                {"belief": ["verified"], "value": "0"}
            ],
            "resolutions": [
                {"belief": ["gated"], "resolution": "emit_verified_claim"},
                {"belief": ["verified"], "resolution": "emit_verified_claim"}
            ],
            "optimality_requested": true
        })
    }

    #[test]
    fn wdp_certificate_check_refuses_extra_fields() {
        let model = arena();
        let payload = json!({"model": model, "certificate": {}, "extra": 1});
        assert_eq!(execute(&payload), Err("WDP_KERNEL_REQUEST_INVALID".to_string()));
        assert_eq!(execute(&json!({"model": {}})), Err("WDP_KERNEL_REQUEST_INVALID".to_string()));
        assert_eq!(execute(&json!([])), Err("WDP_KERNEL_REQUEST_INVALID".to_string()));
    }

    #[test]
    fn wdp_certificate_check_binds_checker_source() {
        let result = execute(&json!({"model": arena(), "certificate": {}})).expect("bounded request");
        let source = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../wdp/src/application_kernel.rs"
        ));
        let independent = hex::encode(Sha256::digest(source));
        let reported = result["checker_source_sha256"].as_str().expect("digest string");
        assert_eq!(reported, independent);
        assert_eq!(result["authority_effect"], "None");
    }

    #[test]
    fn wdp_certificate_check_rejects_empty_certificate() {
        let result = execute(&json!({"model": arena(), "certificate": {}})).expect("bounded request");
        assert_eq!(result["check"]["accepted"], false);
    }

    #[test]
    fn wdp_certificate_check_accepts_pilot_certificate_and_refuses_a_tampered_rank() {
        let model = arena();
        let certificate = pilot_certificate(&model);
        let accepted = execute(&json!({"model": model, "certificate": certificate})).expect("bounded request");
        assert_eq!(accepted["check"]["accepted"], true, "{}", accepted["check"]);
        let mut tampered = certificate.clone();
        tampered["ranks"][0]["rank"] = json!(2);
        let refused = execute(&json!({"model": model, "certificate": tampered})).expect("bounded request");
        assert_eq!(refused["check"]["accepted"], false);
        assert_ne!(accepted["certificate_digest"], refused["certificate_digest"]);
    }
}
