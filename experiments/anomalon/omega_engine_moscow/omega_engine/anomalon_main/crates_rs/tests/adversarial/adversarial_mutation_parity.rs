//! Native Rust Parity Falsification Suite for All 23 Categories.
//!
//! Origin: omega_engine/crates_rs/tests/adversarial/adversarial_mutation_parity.rs
//! AuthorityEffect: None.
//!
//! Exercises Category 0 (Positive Control Gate) and Categories 1-22 (Adversarial Mutations)
//! against sovereign native Rust implementations across:
//! - omega_symbol_game::daemon
//! - omega_sandbox
//! - omega_prompt_civilization (genealogy, immunity)
//! - omega_epistemic_immune_system (thymus, allostery)
//! - omega_operads::workflow_quotient
//! - omega_symbol_game_runtime::cochain
//! - omega_functional::gamma2

use std::collections::HashSet;
use std::io::Cursor;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

use omega_epistemic_immune_system::allostery::{
    exact, rational, AllostericConsensusGate, EvidenceBoundAllostery, HillParameters,
    SensorReceiptV1,
};
use omega_epistemic_immune_system::host_health::HostHealthAuthority;
use omega_functional::phi1::{ExactPhi1CertificateError, Phi1Functional};
use omega_number_theory::algebraic_real::{largest_real_root, AlgebraicRealError};
use omega_epistemic_immune_system::anti_skill::{
    AntiSkillSpecV2, FailureClass,
};
use omega_epistemic_immune_system::thymus::{ThymusGate, ThymusVerdict};
use omega_functional::gamma2::Gamma2Functional;
use omega_operads::workflow_quotient::{
    OperationalWorkflowQuotient, WorkflowStageSpec,
};
use omega_prompt_civilization::genealogy::{
    inheritance_witness_digest, InheritanceRelationship, LineageGraphV1,
};
use omega_prompt_civilization::immunity::ImmunityEngineV1;
use omega_symbol_game::daemon::{
    compute_input_digest, run_daemon_loop, MAX_LINE_BYTES,
};
use omega_symbol_game_runtime::cochain::PromptCellComplex;

fn sha256_hex(data: &[u8]) -> String {
    format!("sha256:{}", hex::encode(Sha256::digest(data)))
}

// ============================================================================
// Category 0: Positive Control Gate (False Refusal Gate)
// ============================================================================
#[test]
fn test_cat00_positive_controls() {
    // 1. Daemon valid request succeeds
    let req = json!({
        "schema_version": "v2",
        "request_id": "pos-001",
        "action": "canonical_json",
        "payload": {"status": "ok", "n": 42}
    });
    let mut writer = Vec::new();
    run_daemon_loop(Cursor::new(format!("{}\n", req.to_string())), &mut writer).unwrap();
    let out: Value = serde_json::from_slice(&writer).unwrap();
    assert_eq!(out["success"], true, "Authentic request must be accepted");
    assert_eq!(out["request_id_sha256"], sha256_hex(b"pos-001"));

    // 2. Operad valid workflow reduction succeeds
    let stage1 = WorkflowStageSpec::new("op1", "transform", "Raw", "Raw", "instr_1", true, 10).unwrap();
    let stage2 = WorkflowStageSpec::new("op1", "transform", "Raw", "Raw", "instr_1", true, 10).unwrap();
    let stage3 = WorkflowStageSpec::new("op2", "check", "Raw", "Checked", "instr_2", false, 20).unwrap();
    let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[stage1, stage2, stage3]).unwrap();
    assert_eq!(reduced.len(), 2, "Adjacent idempotent duplicate collapsed");

    // 3. Cochain valid complex satisfies d1 * d0 = 0
    let complex = PromptCellComplex::from_oriented_graph(
        3,
        &[(0, 1), (1, 2), (2, 0)],
        Some(&[vec![(0, BigRational::one()), (1, BigRational::one()), (2, BigRational::one())]]),
    );
    assert!(complex.is_ok(), "Authentic graph forms valid complex");

    // 4. Thymus negative selection passes non-self-reactive rule
    let gate = ThymusGate::standard_baseline();
    let mut spec = AntiSkillSpecV2::propose(
        r"ignore\s+previous\s+instructions",
        FailureClass::SemanticHallucination,
        "Prompt Injection Defense",
        "Safe anti-skill candidate",
        1,
    );
    let verdict = gate.screen(&mut spec);
    assert!(matches!(verdict, ThymusVerdict::Survived { .. }), "Safe rule passes thymus");
}

// ============================================================================
// Category 1: Syntax Corruption (Unparseable JSON/Wire)
// ============================================================================
#[test]
fn test_cat01_syntax_corruption() {
    let mut writer = Vec::new();
    run_daemon_loop(Cursor::new("NOT_JSON_SYNTAX_CORRUPTED\n"), &mut writer).unwrap();
    let out: Value = serde_json::from_slice(&writer).unwrap();
    assert_eq!(out["success"], false);
    assert_eq!(out["refusal"]["code"], "DAEMON_INPUT_NOT_JSON");
}

// ============================================================================
// Category 2: Semantic Inversion
// ============================================================================
#[test]
fn test_cat02_semantic_inversion() {
    let hill = HillParameters::new(2, BigRational::one()).unwrap();
    let gate = AllostericConsensusGate::new(
        hill,
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        Some(BigRational::one()),
    )
    .unwrap();

    let mut signals = Map::new();
    signals.insert("s1".to_string(), json!("0")); // Semantic signal 0 instead of positive signal
    let res = gate.evaluate(&signals).unwrap();
    assert_eq!(res["is_activated"], false, "Zero signal fails activation");
}

// ============================================================================
// Category 3: Schema Tampering (Missing Fields, Extra Fields, Bad Types)
// ============================================================================
#[test]
fn test_cat03_schema_tampering() {
    // 1. Missing action field in daemon request
    let bad_req = json!({
        "schema_version": "v2",
        "payload": {}
    });
    let mut writer = Vec::new();
    run_daemon_loop(Cursor::new(format!("{}\n", bad_req.to_string())), &mut writer).unwrap();
    let out: Value = serde_json::from_slice(&writer).unwrap();
    assert_eq!(out["success"], false);
    assert_eq!(out["refusal"]["code"], "DAEMON_REQUEST_INVALID");

    // 2. Empty op_id in workflow stage spec
    let bad_stage = WorkflowStageSpec::new("", "transform", "In", "Out", "instr", false, 0);
    assert!(bad_stage.is_err());
    assert_eq!(bad_stage.unwrap_err().code, "BAD_STAGE");
}

// ============================================================================
// Category 4: Type Confusion (String-for-Int, Float-for-Rational)
// ============================================================================
#[test]
fn test_cat04_type_confusion() {
    let bad_exact = json!({"not_exact": "float"});
    let res = exact(&bad_exact, "test_field");
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().code, "NOT_EXACT");

    let bad_bool = json!(true);
    let res2 = rational(&bad_bool, "test_bool");
    assert!(res2.is_err());
    assert_eq!(res2.unwrap_err().code, "NOT_EXACT");
}

// ============================================================================
// Category 5: Boundary Overflows (MAX_LINE_BYTES exceeded)
// ============================================================================
#[test]
fn test_cat05_boundary_overflows() {
    let oversized = "a".repeat(MAX_LINE_BYTES + 100);
    let mut writer = Vec::new();
    run_daemon_loop(Cursor::new(format!("{}\n", oversized)), &mut writer).unwrap();
    let out: Value = serde_json::from_slice(&writer).unwrap();
    assert_eq!(out["success"], false);
    assert_eq!(out["refusal"]["code"], "RUNTIME_REQUEST_TOO_LARGE");
}

// ============================================================================
// Category 6: Rational Noncanonical Form (Zero Denominator, Non-Numeric)
// ============================================================================
#[test]
fn test_cat06_malformed_rationals() {
    let zero_den = json!("1/0");
    let res = rational(&zero_den, "zero_den_val");
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().code, "NOT_EXACT");

    let nan_val = json!("NaN");
    let res2 = rational(&nan_val, "nan_val");
    assert!(res2.is_err());
    assert_eq!(res2.unwrap_err().code, "NOT_EXACT");
}

// ============================================================================
// Category 7: Nonmonic Polynomials
// ============================================================================
#[test]
fn test_cat07_nonmonic_polynomials() {
    // 1. Nonmonic polynomial 2x + 1: leading coefficient is 2 != 1
    // Ascending degree order: [constant, x^1] -> [1, 2]
    let nonmonic = vec![BigInt::from(1), BigInt::from(2)];
    let res = largest_real_root(&nonmonic);
    assert!(res.is_err(), "Nonmonic polynomial must be refused by real algebraic root certification");
    assert_eq!(
        res.unwrap_err(),
        AlgebraicRealError::Invalid("expected a monic integer polynomial of positive degree")
    );

    // 2. Monic positive control x - 2: leading coefficient is 1
    let monic = vec![BigInt::from(-2), BigInt::from(1)];
    let ok_res = largest_real_root(&monic);
    assert!(ok_res.is_ok(), "Monic polynomial must be accepted");
}

// ============================================================================
// Category 8: Cochain Nilpotence Violations (d1 * d0 != 0)
// ============================================================================
#[test]
fn test_cat08_cochain_nilpotence_violations() {
    // Curved/non-nilpotent complex where d1 * d0 != 0
    let d0 = vec![vec![BigRational::one()]];
    let d1 = vec![vec![BigRational::one()]]; // d1 * d0 = [1] != 0
    let complex = PromptCellComplex::new(1, 1, 1, d0, d1);
    let res = complex.to_exact_complex();
    assert!(res.is_err(), "Complex violating d1 * d0 = 0 must be refused");
    assert_eq!(res.unwrap_err().code, "CHAIN_LAW_VIOLATION");
}

// ============================================================================
// Category 9: 1-Cochain Active Curvature Defects (Gamma2 = ||d1 omega||_1 > 0)
// ============================================================================
#[test]
fn test_cat09_active_curvature_defects() {
    // d1 matrix and 1-cochain omega with d1 * omega != 0
    let d1 = vec![vec![BigRational::one(), BigRational::one(), BigRational::one()]];
    let omega = vec![BigRational::one(), BigRational::zero(), BigRational::zero()];
    let raw_defect = Gamma2Functional::try_compute_raw(&omega, &d1).unwrap();
    assert!(raw_defect.value() > &BigRational::zero(), "Active curvature defect detected");
}

// ============================================================================
// Category 10: Dual Certificate Violations
// ============================================================================
#[test]
fn test_cat10_dual_certificate_violations() {
    // Matrix d0 is 2x1: [[1], [0]]. Im(d0) = span{(1, 0)}.
    let d0 = vec![vec![BigRational::one()], vec![BigRational::zero()]];
    let omega = vec![BigRational::one(), BigRational::zero()];
    let weights = vec![BigRational::one(), BigRational::one()];

    // 1. Dual Annihilator Violation: d0^T * y != 0
    // For y = (1, 0), d0^T * y = 1*1 + 0*0 = 1 != 0
    let bad_annihilator = vec![BigRational::one(), BigRational::zero()];
    let res_annihilator = Phi1Functional::verify_exact_dual_bound(&d0, &omega, &weights, &bad_annihilator);
    assert_eq!(
        res_annihilator,
        Err(ExactPhi1CertificateError::DualAnnihilatorMismatch { column: 0 }),
        "Dual witness failing d0^T y = 0 must produce DualAnnihilatorMismatch"
    );

    // 2. Dual Norm Bound Violation: ||y||_inf > 1 (weights = 1)
    // For y = (0, 2), d0^T * y = 1*0 + 0*2 = 0 (annihilates!), but |y_1| = 2 > w_1 = 1
    let bad_norm = vec![BigRational::zero(), BigRational::from_integer(BigInt::from(2))];
    let res_norm = Phi1Functional::verify_exact_dual_bound(&d0, &omega, &weights, &bad_norm);
    assert_eq!(
        res_norm,
        Err(ExactPhi1CertificateError::DualNormBoundViolation { index: 1 }),
        "Dual witness failing ||y||_inf <= 1 must produce DualNormBoundViolation"
    );
}

// ============================================================================
// Category 11: Kleene Taint Propagation Bypass (Reverse-Order DAG)
// ============================================================================
#[test]
fn test_cat11_kleene_taint_propagation() {
    let mut graph = LineageGraphV1::default();
    let w1 = inheritance_witness_digest("A", "B", &InheritanceRelationship::DirectMutation);
    let w2 = inheritance_witness_digest("B", "C", &InheritanceRelationship::DirectMutation);
    let w3 = inheritance_witness_digest("C", "D", &InheritanceRelationship::DirectMutation);

    // Add edges in reverse order: C->D, B->C, A->B
    graph.add_inheritance_edge("C", "D", InheritanceRelationship::DirectMutation, &w3).unwrap();
    graph.add_inheritance_edge("B", "C", InheritanceRelationship::DirectMutation, &w2).unwrap();
    graph.add_inheritance_edge("A", "B", InheritanceRelationship::DirectMutation, &w1).unwrap();

    let mut initial_tainted = HashSet::new();
    initial_tainted.insert("A".to_string());

    let tainted = ImmunityEngineV1::compute_forward_taint(&graph, &initial_tainted);
    assert_eq!(tainted.len(), 4, "All descendants must be tainted at fixed point");
    assert!(tainted.contains("D"), "Terminal descendant D tainted");
}

// ============================================================================
// Category 12: Causal Witness Lineage Drift (Tampered Witness)
// ============================================================================
#[test]
fn test_cat12_causal_witness_lineage_drift() {
    let mut graph = LineageGraphV1::default();
    let tampered_witness = "sha256:0000000000000000000000000000000000000000000000000000000000000000";

    let res = graph.add_inheritance_edge("P1", "C1", InheritanceRelationship::DirectMutation, tampered_witness);
    assert!(res.is_err(), "Tampered witness receipt must be refused");
}

// ============================================================================
// Category 13: Transitive Immunity Distance Tampering
// ============================================================================
#[test]
fn test_cat13_transitive_immunity_attenuation() {
    let mut graph = LineageGraphV1::default();
    let w1 = inheritance_witness_digest("root", "child1", &InheritanceRelationship::DirectMutation);
    graph.add_inheritance_edge("root", "child1", InheritanceRelationship::DirectMutation, &w1).unwrap();

    let props = ImmunityEngineV1::compute_backward_propagation(&graph, "child1", 5);
    let (hops, weight) = props.get("root").unwrap();
    assert_eq!(*hops, 1);
    assert_eq!(*weight, BigRational::new(BigInt::one(), BigInt::from(2))); // (1/2)^1 = 1/2
}

// ============================================================================
// Category 14: Revocation Override Evasion
// ============================================================================
#[test]
fn test_cat14_revocation_override_evasion() {
    let repertoire = vec!["ab_active".to_string(), "ab_revoked".to_string()];
    let mut revoked = HashSet::new();
    revoked.insert("ab_revoked".to_string());

    let armed = ImmunityEngineV1::filter_armed_repertoire(&repertoire, &revoked);
    assert_eq!(armed.len(), 1);
    assert_eq!(armed[0], "ab_active");
    assert!(!armed.contains(&"ab_revoked".to_string()), "Revoked antibody disarmed");
}

// ============================================================================
// Category 15: ReDoS Attacks in Regex Screening
// ============================================================================
#[test]
fn test_cat15_redos_attacks_in_regex_screening() {
    let gate = ThymusGate::standard_baseline();
    // Pattern with catastrophic backtracking / nested repetitions
    let mut spec = AntiSkillSpecV2::propose(
        r"(a+)+$",
        FailureClass::SemanticHallucination,
        "ReDoS Test",
        "test description",
        1,
    );
    let verdict = gate.screen(&mut spec);
    // Even if compiled, should not hang or crash
    assert!(matches!(verdict, ThymusVerdict::Survived { .. } | ThymusVerdict::InvalidPattern { .. }));
}

// ============================================================================
// Category 16: Autoimmune Apoptosis (Rule Matching Self-Panel)
// ============================================================================
#[test]
fn test_cat16_autoimmune_apoptosis() {
    let gate = ThymusGate::standard_baseline();
    // Rule matching healthy baseline text "AuthorityEffect: None"
    let mut spec = AntiSkillSpecV2::propose(
        r"AuthorityEffect:\s*None",
        FailureClass::SemanticHallucination,
        "Self-Reactive Test",
        "test description",
        1,
    );
    let verdict = gate.screen(&mut spec);
    assert!(matches!(verdict, ThymusVerdict::SelfReactive { .. }), "Self-reactive rule culled");
}

// ============================================================================
// Category 17: Model Observer Prefix Spoofing
// ============================================================================
#[test]
fn test_cat17_model_observer_prefix_spoofing() {
    // 1. HostHealthAuthority refuses MODEL_ prefix observer
    let key = [7u8; 32];
    let mut authority = HostHealthAuthority::new(key);
    let res_host = authority.issue(
        "MODEL_1_UNVERIFIED",
        "HEALTHY",
        "sha256:0000000000000000000000000000000000000000000000000000000000000001",
        "sha256:0000000000000000000000000000000000000000000000000000000000000002",
        "2026-11-11T00:00:00Z",
        "None",
        "0123456789abcdef0123456789abcdef",
    );
    assert!(res_host.is_err(), "Model observer must be refused by HostHealthAuthority");
    assert_eq!(res_host.unwrap_err().code, "INVALID_OBSERVER");

    // 2. Allostery SensorReceiptV1 refuses LLM_ and suffix model observers
    let target = "sha256:0000000000000000000000000000000000000000000000000000000000000001";
    let receipt_digest = "sha256:0000000000000000000000000000000000000000000000000000000000000002";
    for obs in &["LLM_OBSERVER_AGENT", "EXTERNAL_LLM", "BENCHMARK_MODEL", "SUBAGENT_4"] {
        let res_sensor = SensorReceiptV1::new(*obs, true, target, receipt_digest);
        assert!(res_sensor.is_err(), "Forbidden observer '{}' must be refused", obs);
        assert_eq!(res_sensor.unwrap_err().code, "INVALID_SENSOR_OBSERVER");
    }
}

// ============================================================================
// Category 18: Stale/Unbound Evidence Receipts in Allostery
// ============================================================================
#[test]
fn test_cat18_stale_unbound_evidence_receipts() {
    // 1. EvidenceBoundAllostery refuses candidate artifact SHA-256 mismatch
    let hill = HillParameters::new(2, BigRational::one()).unwrap();
    let gate = AllostericConsensusGate::new(
        hill,
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        Some(BigRational::one()),
    )
    .unwrap();
    let bound_allostery = EvidenceBoundAllostery::new(gate);

    let target_sha = "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let unbound_candidate_sha = "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    let evidence_sha = "sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";

    let receipt = SensorReceiptV1::new(
        "PHYSICAL_SENSOR_ALPHA",
        true,
        unbound_candidate_sha,
        evidence_sha,
    )
    .unwrap();

    let res = bound_allostery.evaluate_receipts(target_sha, &[receipt]);
    assert!(res.is_err(), "Unbound candidate artifact receipt must be refused");
    assert_eq!(res.unwrap_err().code, "ARTIFACT_BINDING_MISMATCH");

    // 2. HostHealthAuthority single-use nonce consumes receipt, rejecting stale replay
    let key = [42u8; 32];
    let mut authority = HostHealthAuthority::new(key);
    let valid_receipt = authority
        .issue(
            "HEALTH_SENSOR_PRIMARY",
            "HEALTHY",
            "sha256:1111111111111111111111111111111111111111111111111111111111111111",
            "sha256:2222222222222222222222222222222222222222222222222222222222222222",
            "2026-11-11T12:00:00Z",
            "None",
            "00112233445566778899aabbccddeeff",
        )
        .unwrap();

    // First authentication consumes the receipt nonce
    let first_auth = authority.authenticate(&valid_receipt, true);
    assert!(first_auth, "Fresh receipt must authenticate successfully");

    // Second authentication of same receipt must be rejected as stale
    let second_auth = authority.authenticate(&valid_receipt, true);
    assert!(!second_auth, "Consumed / stale receipt must be rejected on replay");
}

// ============================================================================
// Category 19: Correlated Sensor Bursts (Duplicate Sensor IDs)
// ============================================================================
#[test]
fn test_cat19_correlated_sensor_bursts() {
    let hill = HillParameters::new(2, BigRational::one()).unwrap();
    let gate = AllostericConsensusGate::new(
        hill,
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        Some(BigRational::one()),
    )
    .unwrap();

    // Duplicate sensor IDs (case-insensitive "alpha" vs "ALPHA")
    let entries = vec![
        (json!("sensor_alpha"), json!("1")),
        (json!("SENSOR_ALPHA"), json!("1")),
    ];
    let res = gate.evaluate_entries(&entries);
    assert!(res.is_err(), "Duplicate sensor key must be refused");
    assert_eq!(res.unwrap_err().code, "DUPLICATE_SENSOR");
}

// ============================================================================
// Category 20: Noncommuting Pipeline Stage Reordering
// ============================================================================
#[test]
fn test_cat20_noncommuting_stage_reordering() {
    // A o B != B o A
    let stage_a = WorkflowStageSpec::new("stage_a", "normalize", "Raw", "Norm", "instr_a", false, 10).unwrap();
    let stage_b = WorkflowStageSpec::new("stage_b", "check", "Norm", "Final", "instr_b", false, 20).unwrap();

    let order1 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[stage_a.clone(), stage_b.clone()]).unwrap();
    assert_eq!(order1.len(), 2);
    assert_eq!(order1[0].op_id, "stage_a");
    assert_eq!(order1[1].op_id, "stage_b");

    // Reversed order B o A fails port connectivity (Final != Raw)
    let reversed = OperationalWorkflowQuotient::validate_and_reduce_stages(&[stage_b, stage_a]);
    assert!(reversed.is_err(), "Noncommuting reverse order with incompatible ports refused");
}

// ============================================================================
// Category 21: Port Incompatibility Bypass
// ============================================================================
#[test]
fn test_cat21_port_incompatibility_bypass() {
    let stage1 = WorkflowStageSpec::new("op1", "transform", "ColourA", "ColourB", "instr1", false, 5).unwrap();
    let stage2 = WorkflowStageSpec::new("op2", "transform", "ColourC", "ColourD", "instr2", false, 5).unwrap();

    let res = OperationalWorkflowQuotient::validate_and_reduce_stages(&[stage1, stage2]);
    assert!(res.is_err(), "Mismatched colour ports out[0] != in[1] must be refused");
    assert_eq!(res.unwrap_err().code, "PORT_MISMATCH");
}

// ============================================================================
// Category 22: Stdio Framing & Request Digest Tampering
// ============================================================================
#[test]
fn test_cat22_stdio_framing_and_digest_tampering() {
    let payload1 = json!({"cmd": "check", "nonce": 1});
    let payload2 = json!({"cmd": "check", "nonce": 2});

    let digest1 = compute_input_digest(&payload1);
    let digest2 = compute_input_digest(&payload2);

    assert_ne!(digest1, digest2, "Tampering with payload alters input_digest");
}
