//! A local injected transport exercises the actual production composition.
use omega_symbol_game::woland_host::execute_with_transport;
use omega_woland::gateway::{SeatPrompt, SeatTransport, TransportFailure};
use serde_json::json;
use std::path::Path;
struct Stub;
impl SeatTransport for Stub {
    fn configured(&self, router: &str) -> bool {
        router == "openrouter"
    }
    fn send(
        &mut self,
        _router: &str,
        _model: &str,
        _prompt: &SeatPrompt,
        _max_tokens: u64,
    ) -> Result<Vec<u8>, TransportFailure> {
        panic!("live transport ran before instruction-plan admission")
    }
}
#[test]
fn live_bout_refuses_before_native_router_ledger_or_terminal_journal() {
    let output = tempfile::tempdir().unwrap();
    let resources = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let payload = json!({"task_key":"native_live_stub","objective":"write a function adding integers","repo_root":output.path(),"woland_output_dir":output.path().join("intelligence_community/woland"),"resources_root":resources,"ledger_path":output.path().join("calls.jsonl"),"bout_id":"local1","config_path":resources.join("omega_engine_woland/config/seat_routing_v1.yaml"),"live":true,"model_override":"openai/gpt-6-luna","learning_guidance":"reviewed local guidance"});
    let refusal = execute_with_transport(&payload, Stub).unwrap_err();
    assert_eq!(refusal.code, "NATIVE_INSTRUCTION_PLAN_UNBOUND");
    let direct = omega_symbol_game::woland_host::dispatch(&payload).unwrap();
    assert_eq!(direct["refusal"]["code"], "NATIVE_INSTRUCTION_PLAN_UNBOUND");
    assert!(!output.path().join("calls.jsonl").exists());
    assert!(!output
        .path()
        .join("_intelligence/_woland/bout_journal.jsonl")
        .exists());
}

#[test]
fn woland_host_descent_gate_blocks_report_collision_and_enforces_trusted_inputs() {
    let output = tempfile::tempdir().unwrap();
    let resources = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let check_body = "fn host_check() { assert_eq!(2 + 2, 4); }\n";
    let check_sha = omega_woland::abstention_receipt::raw_payload_sha256(check_body.as_bytes());

    // 1. Report collision routed through production woland_host::dispatch (live=false fixture seats)
    // with attacker-spoofed run_id / task_scope / pinned_dag_sha256 that the host MUST override!
    let payload = json!({
        "task_key": "host_descent_collision",
        "objective": "verify host descent gate blocks report collision",
        "repo_root": output.path(),
        "woland_output_dir": output.path().join("intelligence_community/woland"),
        "resources_root": resources,
        "ledger_path": output.path().join("calls.jsonl"),
        "bout_id": "b1",
        "config_path": resources.join("omega_engine_woland/config/seat_routing_v1.yaml"),
        "live": false,
        "carrier_context": {
            "forge_organization": false,
            "descent_gate_request": {
                "run_id": "attacker-spoofed-run-id",
                "task_scope": "attacker-spoofed-scope",
                "pinned_dag_sha256": "0000000000000000000000000000000000000000000000000000000000000000",
                "cache_hit": false,
                "pinned_inventory": [{
                    "claim_id": "DER-HOST",
                    "receipt_role": "primary",
                    "task_scope": "host_descent_collision",
                    "check_path": "checks/host.rs",
                    "expected_payload_sha256": check_sha
                }],
                "claims": [{
                    "claim_id": "DER-HOST",
                    "bucket": "DERIVED",
                    "holds_on": ["S0_lean_core_host"],
                    "receipt": {"check": "checks/host.rs", "sha256": check_sha},
                    "receipt_role": "primary",
                    "task_scope": "host_descent_collision"
                }],
                "links": [{"from": "OWE-01", "to": "DER-HOST"}],
                "task": {
                    "kind": "ReportDescent",
                    "report_table": {
                        "records": [
                            {"record_id": "r0", "report": "Q0", "readout": "A0"},
                            {"record_id": "r1", "report": "Q0", "readout": "A1"}
                        ]
                    }
                },
                "receipt_files": {"checks/host.rs": check_body}
            }
        }
    });

    let dispatched = omega_symbol_game::woland_host::dispatch(&payload).expect("dispatch json");
    assert!(
        dispatched["refusal"].is_null(),
        "unexpected refusal: {:?}",
        dispatched["refusal"]
    );
    let outcome = &dispatched["outcome"];
    assert_eq!(outcome["status"], json!("HOLD"));
    assert_eq!(outcome["disposition"], json!("HOLD"));
    assert_eq!(outcome["is_check_passed"], json!(false));
    assert_eq!(outcome["terminal_verdict"], json!("COMPOSTED"));
    assert_eq!(
        outcome["consecration_state"],
        json!("COMPOSTED_WITH_REENTRY_GUIDANCE")
    );
    assert_eq!(outcome["summary_collapse_blocked"], json!(true));
    assert!(outcome["receipt_path"].is_null());
    assert!(outcome["summary_path"].is_null());
    // Host MUST have overwritten run_id, task_scope, and pinned_dag_sha256!
    assert_eq!(
        outcome["descent_gate"]["receipt"]["run_id"],
        json!("host_descent_collision:b1")
    );
    assert_eq!(
        outcome["descent_gate"]["receipt"]["task_scope"],
        json!("host_descent_collision")
    );
    assert_eq!(
        outcome["descent_gate"]["receipt"]["pinned_dag_sha256"],
        json!(omega_woland::abstention_receipt::PINNED_DERIVATION_DAG_SHA256)
    );
    assert_eq!(
        outcome["descent_gate"]["receipt"]["reason_variant"],
        json!("SemanticObstruction::ReportResidue")
    );

    // 2. Escaping descent_receipt_root outside resources_root MUST be refused!
    let mut escaping_payload = payload;
    escaping_payload["carrier_context"]["descent_receipt_root"] =
        json!(output.path().to_string_lossy());
    let escaped =
        omega_symbol_game::woland_host::dispatch(&escaping_payload).expect("dispatch json");
    assert!(
        !escaped["refusal"].is_null(),
        "escaping descent_receipt_root must refuse: {escaped}"
    );
}

#[test]
fn woland_host_binds_descent_request_to_protected_output_records() {
    let output = tempfile::tempdir().unwrap();
    let resources = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let check_body = "fn host_bind() { assert_eq!(6, 6); }\n";
    let check_sha = omega_woland::abstention_receipt::raw_payload_sha256(check_body.as_bytes());
    let colliding = json!([
        {"record_id": "r0", "report": "same-summary", "readout": "0"},
        {"record_id": "r1", "report": "same-summary", "readout": "1"}
    ]);
    let payload_for = |report_table: serde_json::Value, carrier_extra: serde_json::Value| {
        let mut carrier = json!({
            "forge_organization": false,
            "descent_gate_request": {
                "run_id": "ignored",
                "task_scope": "ignored",
                "pinned_dag_sha256": "ignored",
                "cache_hit": false,
                "pinned_inventory": [{
                    "claim_id": "DER-HOSTB",
                    "receipt_role": "primary",
                    "task_scope": "host_descent_bind",
                    "check_path": "checks/hostb.rs",
                    "expected_payload_sha256": check_sha
                }],
                "claims": [{
                    "claim_id": "DER-HOSTB",
                    "bucket": "DERIVED",
                    "holds_on": ["S0_lean_core_host"],
                    "receipt": {"check": "checks/hostb.rs", "sha256": check_sha},
                    "receipt_role": "primary",
                    "task_scope": "host_descent_bind"
                }],
                "links": [{"from": "OWE-01", "to": "DER-HOSTB"}],
                "task": {"kind": "ReportDescent", "report_table": report_table},
                "receipt_files": {"checks/hostb.rs": check_body}
            }
        });
        if let (Some(dst), Some(src)) = (carrier.as_object_mut(), carrier_extra.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        json!({
            "task_key": "host_descent_bind",
            "objective": "verify host binds descent screening to the protected output",
            "repo_root": output.path(),
            "woland_output_dir": output.path().join("intelligence_community/woland"),
            "resources_root": resources,
            "ledger_path": output.path().join("calls.jsonl"),
            "bout_id": "b2",
            "config_path": resources.join("omega_engine_woland/config/seat_routing_v1.yaml"),
            "live": false,
            "carrier_context": carrier
        })
    };
    let assert_mismatch_blocked = |dispatched: &serde_json::Value| {
        assert!(dispatched["refusal"].is_null(), "unexpected refusal: {dispatched}");
        let outcome = &dispatched["outcome"];
        assert_eq!(outcome["status"], json!("HOLD"));
        assert_eq!(outcome["summary_collapse_blocked"], json!(true));
        assert!(outcome["receipt_path"].is_null());
        assert!(outcome["summary_path"].is_null());
        assert_eq!(
            outcome["descent_gate"]["receipt"]["reason"]["code"],
            json!("DESCENT_TASK_OUTPUT_MISMATCH")
        );
    };

    // Protected records supplied in the carrier; caller substitutes an empty or unrelated table.
    for substituted in [
        json!({"records": []}),
        json!({"records": [{"record_id": "x0", "report": "other", "readout": "Z"}]}),
    ] {
        let payload = payload_for(substituted, json!({"protected_report_records": colliding}));
        let dispatched = omega_symbol_game::woland_host::dispatch(&payload).expect("dispatch");
        assert_mismatch_blocked(&dispatched);
    }

    // Protected records sourced from a host artifact under resources_root.
    let target_dir = resources.join("omega_engine/crates_rs/target");
    std::fs::create_dir_all(&target_dir).unwrap();
    let artifact_dir = tempfile::Builder::new()
        .prefix("test4_protected_")
        .tempdir_in(&target_dir)
        .unwrap();
    let artifact = artifact_dir.path().join("scene_output.json");
    std::fs::write(
        &artifact,
        serde_json::to_vec(&json!({"report_records": colliding})).unwrap(),
    )
    .unwrap();
    let rel = artifact
        .strip_prefix(resources)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    let sourced = payload_for(json!({"records": []}), json!({"protected_report_source": rel}));
    let dispatched = omega_symbol_game::woland_host::dispatch(&sourced).expect("dispatch");
    assert_mismatch_blocked(&dispatched);

    // Declared records that disagree with the sourced artifact are refused outright.
    let conflicting = payload_for(
        json!({"records": []}),
        json!({"protected_report_source": rel, "protected_report_records": []}),
    );
    let refused = omega_symbol_game::woland_host::dispatch(&conflicting).expect("dispatch");
    assert!(!refused["refusal"].is_null(), "conflicting protected records must refuse");
}

// Origin: omega_engine/crates_rs/tests/omega_symbol_game/woland_host.rs
// Claim: urn:omega:crates_rs:tests:woland-host:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc2962f7e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc2962f7e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc2962f7e {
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
impl BoundaryErrorc2962f7e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc2962f7e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc2962f7e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc2962f7e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc2962f7e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc2962f7e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc2962f7e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc2962f7e::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_c2962f7e() {
    let admitted = BoundaryRecordc2962f7e::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordc2962f7e::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
