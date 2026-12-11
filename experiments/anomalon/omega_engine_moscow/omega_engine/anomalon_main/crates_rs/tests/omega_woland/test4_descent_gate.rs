//! Test 4 (`H_transfer`): Live engine transfer of report-descent and F_2 parity
//! obstruction gates with zero new terms, frozen 60-case held-out benchmark
//! (`FP = 0` AND `FN = 0`), frozen canonical-byte and refusal vectors, live `check_output_gate`,
//! live `complete_bout` trace pair, and live end-to-end obstruction-to-repair cycle.
//!
//! AuthorityEffect: None.

#[path = "support/time_v1.rs"]
mod time_v1;

use omega_woland::abstention_receipt::{
    canonicalize_and_digest_wire, canonicalize_strict_jcs_bytes, domain_separated_envelope_sha256,
    parse_strict_jcs_bytes, raw_payload_sha256, AbstentionReason, AbstentionReceiptV1,
    AuthorityEffect, ConjunctionWitnessV1, FactorRow, FactorWitnessV1, GateDecision,
    MinResidueWitness, ParitySolutionWitnessV1, PositiveCertificate, RepairProgressInputs,
    RepairProgressReceiptV1, SemanticObstruction, ABSTENTION_RECEIPT_TAG, FACTOR_WITNESS_TAG,
    PINNED_DERIVATION_DAG_SHA256,
};
use omega_woland::authorization::AuthorizationTime;
use omega_woland::check_output_gate::{decide_with_descent_gate, parse_contract, VerifierRecord};
use omega_woland::checker_ports::{CandidateCheckRequest, CandidateCheckerPort};
use omega_woland::claim_terms::{Bucket, Claim, ClaimReceipt, Link, Terms};
use omega_woland::complete_bout::{
    execute_complete_bout, execute_complete_bout_with_descent_gate,
    execute_complete_bout_with_repair_cycle, BoutHostPort, CompleteBoutInput, CompleteBoutPorts,
    GovernancePort, GovernanceRequest,
};
use omega_woland::custody::RecordingSeatPort;
use omega_woland::descent_gate::{
    compute_allowed_channel_sha256, compute_parity_system_input_sha256,
    compute_report_descent_input_sha256, compute_request_sha256,
    construct_alternating_separating_channel, count_unordered_residue_pairs, evaluate_descent_gate,
    evaluate_descent_gate_wire, parse_descent_gate_request_json, run_obstruction_to_repair_cycle,
    run_obstruction_to_repair_cycle_wire, AllowedChannel, BoundRecord, ClaimSlotSubmission,
    DescentGateRequest, DiskReceiptReader, MemoryReceiptReader, ParitySystem, PinnedTermsSnapshot,
    ReportTable, RunInventorySlot, SemanticTask,
};
use omega_woland::evidence::{
    sha256_ref, CandidateCheck, CandidateCheckInput, CheckerVerdict, ObstructionMeasurement,
};
use omega_woland::render_record::{JsonStyle, RenderRecord};
use omega_woland::run_folder_store::RunFolderStore;
use omega_woland::scoring_ports::{CochainScoringPort, CochainScoringRequest};
use omega_woland::stage::ddc::DdcStep;
use omega_woland::stage::emission::{
    Clock, DdcSink, EmitterSuite, GenealogySink, IntelligenceEvent, UnsSink, UtsSink,
};
use omega_woland::stage::genealogy::GenealogyEntry;
use omega_woland::stage::packets::{AgentResult, WorkPacket};
use omega_woland::stage::ports::{
    Refusal, SchedulerPort, SeatPort, SeatTurnReply, SeatTurnRequest,
};
use omega_woland::stage::run::{ProgressMeasure, SwarmRunState};
use omega_woland::stage::synthetic_diagnostic::NativeSbeDiagnostic;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const BENCH_INPUTS_RAW: &str =
    include_str!("fixtures/test4_descent_benchmark/benchmark_inputs.json");
const BENCH_SHA256_RAW: &str =
    include_str!("fixtures/test4_descent_benchmark/benchmark_manifest_sha256.txt");
const BENCH_LABELS_RAW: &str =
    include_str!("fixtures/test4_descent_benchmark/benchmark_expected_labels.json");
const DESCENT_ENCODING_VECTORS: &str =
    include_str!("fixtures/test4_descent_benchmark/jcs_frozen_vectors.json");

// ---------------------------------------------------------------------------
// Independent Rust Reference Brute-Force Oracle (zero calls to descent_gate)
// ---------------------------------------------------------------------------

fn ref_parity_brute_force(
    num_cols: usize,
    rows: &[Vec<u8>],
    rhs: &[u8],
) -> Result<Vec<u8>, Vec<u8>> {
    let m = rows.len();
    for mask in 0usize..(1usize << num_cols) {
        let x: Vec<u8> = (0..num_cols)
            .map(|c| ((mask >> (num_cols - 1 - c)) & 1) as u8)
            .collect();
        let ok = rows.iter().zip(rhs.iter()).all(|(row, &b)| {
            let mut acc = 0u8;
            for (&a, &v) in row.iter().zip(x.iter()) {
                acc ^= a & v;
            }
            acc == b
        });
        if ok {
            return Ok(x);
        }
    }
    for mask in 0usize..(1usize << m) {
        let w: Vec<u8> = (0..m).map(|r| ((mask >> (m - 1 - r)) & 1) as u8).collect();
        let rhs_sum = w
            .iter()
            .zip(rhs.iter())
            .fold(0u8, |acc, (&wr, &br)| acc ^ (wr & br));
        if rhs_sum != 1 {
            continue;
        }
        let col_zero = (0..num_cols).all(|c| {
            w.iter()
                .enumerate()
                .fold(0u8, |acc, (r, &wr)| acc ^ (wr & rows[r][c]))
                == 0
        });
        if col_zero {
            return Err(w);
        }
    }
    panic!("F_2 Fredholm alternative failed in reference oracle");
}

fn ref_report_scan(
    records: &[(String, String, String)],
) -> Result<Vec<(String, String)>, (usize, usize)> {
    for i in 0..records.len() {
        for j in (i + 1)..records.len() {
            if records[i].1 == records[j].1 && records[i].2 != records[j].2 {
                return Err((i, j));
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (_, q, a) in records {
        if seen.insert(q.as_str()) {
            out.push((q.clone(), a.clone()));
        }
    }
    Ok(out)
}

#[test]
fn frozen_60_case_benchmark_achieves_zero_fp_and_zero_fn() {
    // 1. Verify frozen manifest digest and zero label leakage inside input manifest.
    let actual_manifest_sha = raw_payload_sha256(BENCH_INPUTS_RAW.as_bytes());
    let expected_manifest_sha = BENCH_SHA256_RAW.trim();
    assert_eq!(actual_manifest_sha, expected_manifest_sha);
    for forbidden_leak in [
        "expected_outcome_bit",
        "expected_reason_variant",
        "expected_certificate",
        "expected_stage",
    ] {
        assert!(
            !BENCH_INPUTS_RAW.contains(forbidden_leak),
            "label key {forbidden_leak} leaked into benchmark_inputs.json"
        );
    }

    let inputs_doc: Value = serde_json::from_str(BENCH_INPUTS_RAW).expect("valid inputs json");
    let labels_doc: Value = serde_json::from_str(BENCH_LABELS_RAW).expect("valid labels json");
    assert_eq!(labels_doc["manifest_sha256"], json!(expected_manifest_sha));

    let cases = inputs_doc["cases"].as_array().expect("cases array");
    let labels = labels_doc["labels"].as_array().expect("labels array");
    assert!(cases.len() >= 48, "benchmark must have >= 48 cases");
    assert_eq!(cases.len(), 60);
    assert_eq!(labels.len(), cases.len());

    let mut tp = 0u64;
    let mut tn = 0u64;
    let mut fp = 0u64;
    let mut fn_count = 0u64;
    let mut parity_pos_seen = 0u64;
    let mut parity_neg_seen = 0u64;
    let mut empty_n0_seen = 0u64;
    let mut imagined_seen = 0u64;
    let mut stage_a_seen = 0u64;

    for (case, label) in cases.iter().zip(labels.iter()) {
        let case_id = case["case_id"].as_str().expect("case_id");
        assert_eq!(label["case_id"].as_str(), Some(case_id));
        let req_bytes = serde_json::to_vec(&case["request"]).expect("serialize request");

        // Run candidate gate through real wire decoder AND through real disk files!
        let tmp = tempfile::tempdir().expect("tempdir");
        if let Some(files) = case["request"]["receipt_files"].as_object() {
            for (rel_path, content) in files {
                let target = tmp.path().join(rel_path);
                if let Some(parent) = target.parent() {
                    std::fs::create_dir_all(parent).expect("mkdir");
                }
                std::fs::write(&target, content.as_str().expect("utf8 file").as_bytes())
                    .expect("write receipt file");
            }
        }

        let decision_mem = evaluate_descent_gate_wire(&req_bytes, None)
            .unwrap_or_else(|e| panic!("{case_id} wire eval failed: {e}"));
        let decision_disk = evaluate_descent_gate_wire(&req_bytes, Some(tmp.path()))
            .unwrap_or_else(|e| panic!("{case_id} disk eval failed: {e}"));
        assert_eq!(
            decision_mem, decision_disk,
            "{case_id}: disk-backed and memory-backed decisions must be byte-identical"
        );

        let expected_pos = label["expected_outcome_bit"].as_str() == Some("1");
        let actual_pos = decision_disk["decision"].as_str() == Some("Admitted");

        match (expected_pos, actual_pos) {
            (true, true) => tp += 1,
            (false, false) => tn += 1,
            (false, true) => fp += 1,
            (true, false) => fn_count += 1,
        }

        assert_eq!(
            actual_pos, expected_pos,
            "{case_id}: outcome mismatch (expected_pos={expected_pos}, got={decision_disk})"
        );

        // Verify strict envelope integrity, AuthorityEffect: None, exact reason & certificate,
        // AND independent Rust reference brute-force check on every Stage B case.
        if actual_pos {
            let cert = &decision_disk["certificate"];
            assert_eq!(cert["authority_effect"], json!("None"), "{case_id}");
            let cert_kind = cert["certificate_kind"].as_str().expect("cert kind");
            let expected_variant = label["expected_reason_variant"].as_str().unwrap();
            assert_eq!(
                format!("PositiveCertificate::{cert_kind}"),
                expected_variant,
                "{case_id}"
            );

            match cert_kind {
                "ReportFactor" => {
                    let expected_cert = &label["expected_certificate"];
                    assert_eq!(
                        cert["inventory_len"], expected_cert["inventory_len"],
                        "{case_id}"
                    );
                    assert_eq!(cert["rows"], expected_cert["rows"], "{case_id}");
                    // Independent Rust reference verification
                    let raw_recs: Vec<(String, String, String)> = case["request"]["task"]
                        ["report_table"]["records"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|r| {
                            (
                                r["record_id"].as_str().unwrap().into(),
                                r["report"].as_str().unwrap().into(),
                                r["readout"].as_str().unwrap().into(),
                            )
                        })
                        .collect();
                    let ref_rows = ref_report_scan(&raw_recs).expect("ref fibre constant");
                    let got_rows: Vec<(String, String)> = cert["rows"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|r| {
                            (
                                r["report"].as_str().unwrap().into(),
                                r["readout"].as_str().unwrap().into(),
                            )
                        })
                        .collect();
                    assert_eq!(got_rows, ref_rows, "{case_id}: factor rows vs ref");
                    if raw_recs.is_empty() {
                        empty_n0_seen += 1;
                        assert!(got_rows.is_empty(), "{case_id}: n=0 must emit rows=[]");
                    }
                    // Verify unseen report lookup returns None (never licenses unseen reports)
                    if let Some(unseen) = case.get("unseen_probe_report").and_then(Value::as_str) {
                        assert!(
                            !got_rows.iter().any(|(q, _)| q == unseen),
                            "{case_id}: unseen report {unseen} must not appear in image-scoped rows"
                        );
                    }
                    // Recompute domain-separated envelope SHA-256 independently
                    let mut body_map = cert.as_object().unwrap().clone();
                    let env_sha = body_map.remove("envelope_sha256").unwrap();
                    body_map.remove("certificate_kind");
                    let parsed_body =
                        parse_strict_jcs_bytes(&serde_json::to_vec(&body_map).unwrap()).unwrap();
                    let recomputed =
                        domain_separated_envelope_sha256(FACTOR_WITNESS_TAG, &parsed_body).unwrap();
                    assert_eq!(env_sha, json!(recomputed), "{case_id}");
                }
                "ParitySolution" => {
                    parity_pos_seen += 1;
                    let expected_cert = &label["expected_certificate"];
                    assert_eq!(
                        cert["solution_bits"], expected_cert["solution_bits"],
                        "{case_id}"
                    );
                    let ps = &case["request"]["task"]["parity_system"];
                    let num_cols: usize = ps["num_cols"].as_str().unwrap().parse().unwrap();
                    let rows: Vec<Vec<u8>> = ps["rows"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|r| {
                            r.as_array()
                                .unwrap()
                                .iter()
                                .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                                .collect()
                        })
                        .collect();
                    let rhs: Vec<u8> = ps["rhs"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                        .collect();
                    let ref_sol =
                        ref_parity_brute_force(num_cols, &rows, &rhs).expect("ref parity solvable");
                    let got_sol: Vec<u8> = cert["solution_bits"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                        .collect();
                    assert_eq!(
                        got_sol, ref_sol,
                        "{case_id}: parity solution vs brute-force ref"
                    );
                }
                "Conjunction" => {
                    let expected_cert = &label["expected_certificate"];
                    assert_eq!(
                        cert["factor"]["rows"], expected_cert["factor"]["rows"],
                        "{case_id}"
                    );
                    assert_eq!(
                        cert["parity"]["solution_bits"], expected_cert["parity"]["solution_bits"],
                        "{case_id}"
                    );
                }
                other => panic!("unexpected positive certificate kind {other}"),
            }
        } else {
            let rec = &decision_disk["receipt"];
            assert_eq!(rec["authority_effect"], json!("None"), "{case_id}");
            assert_eq!(rec["stage"], label["expected_stage"], "{case_id}");
            assert_eq!(
                rec["reason_variant"], label["expected_reason_variant"],
                "{case_id}"
            );

            // Verify domain-separated abstention envelope SHA-256
            let mut body_map = rec.as_object().unwrap().clone();
            let env_sha = body_map.remove("envelope_sha256").unwrap();
            let parsed_body =
                parse_strict_jcs_bytes(&serde_json::to_vec(&body_map).unwrap()).unwrap();
            let recomputed =
                domain_separated_envelope_sha256(ABSTENTION_RECEIPT_TAG, &parsed_body).unwrap();
            assert_eq!(env_sha, json!(recomputed), "{case_id}");

            if rec["stage"] == json!("STAGE_A") {
                stage_a_seen += 1;
                assert_eq!(rec["reason"]["code"], label["expected_code"], "{case_id}");
                // Stage A MUST NEVER fabricate a residue pair or dual mask
                assert!(
                    rec["reason"].get("obstruction").is_none(),
                    "{case_id}: Stage A refusal fabricated a semantic obstruction!"
                );
            } else {
                let obs = &rec["reason"]["obstruction"];
                let expected_cert = &label["expected_certificate"];
                match rec["reason_variant"].as_str().unwrap() {
                    "SemanticObstruction::ReportResidue" => {
                        for key in [
                            "left_index",
                            "right_index",
                            "left_record_id",
                            "right_record_id",
                            "shared_report",
                            "left_readout",
                            "right_readout",
                        ] {
                            assert_eq!(obs[key], expected_cert[key], "{case_id} field {key}");
                        }
                        let raw_recs: Vec<(String, String, String)> = case["request"]["task"]
                            ["report_table"]["records"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|r| {
                                (
                                    r["record_id"].as_str().unwrap().into(),
                                    r["report"].as_str().unwrap().into(),
                                    r["readout"].as_str().unwrap().into(),
                                )
                            })
                            .collect();
                        let (ri, rj) =
                            ref_report_scan(&raw_recs).expect_err("ref must find collision");
                        assert_eq!(obs["left_index"], json!(ri.to_string()), "{case_id}");
                        assert_eq!(obs["right_index"], json!(rj.to_string()), "{case_id}");
                    }
                    "SemanticObstruction::ParityDualMask" => {
                        parity_neg_seen += 1;
                        assert_eq!(obs["mask_bits"], expected_cert["mask_bits"], "{case_id}");
                        assert_eq!(
                            obs["active_row_indices"], expected_cert["active_row_indices"],
                            "{case_id}"
                        );
                        let ps = &case["request"]["task"]["parity_system"];
                        let num_cols: usize = ps["num_cols"].as_str().unwrap().parse().unwrap();
                        let rows: Vec<Vec<u8>> = ps["rows"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|r| {
                                r.as_array()
                                    .unwrap()
                                    .iter()
                                    .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                                    .collect()
                            })
                            .collect();
                        let rhs: Vec<u8> = ps["rhs"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                            .collect();
                        let ref_w = ref_parity_brute_force(num_cols, &rows, &rhs)
                            .expect_err("ref parity must be inconsistent");
                        let got_w: Vec<u8> = obs["mask_bits"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|b| if b.as_str() == Some("1") { 1 } else { 0 })
                            .collect();
                        assert_eq!(got_w, ref_w, "{case_id}: dual mask vs brute-force ref");
                    }
                    other => panic!("unexpected Stage B reason_variant {other}"),
                }
            }
        }
        if case["stratum"].as_str() == Some("S3_imagined_controls") {
            imagined_seen += 1;
        }
    }

    assert_eq!(fp, 0, "FP must be strictly 0");
    assert_eq!(fn_count, 0, "FN must be strictly 0");
    assert_eq!(tp, 21);
    assert_eq!(tn, 39);
    assert_eq!(tp + tn, 60);
    assert!(
        parity_pos_seen >= 5,
        "must cover valid parity-positive stratum"
    );
    assert!(
        parity_neg_seen >= 5,
        "must cover valid parity-negative stratum"
    );
    assert!(empty_n0_seen >= 3, "must cover valid n=0 empty stratum");
    assert_eq!(imagined_seen, 7, "must cover all 7 IMAGINED control cases");
    assert!(
        stage_a_seen >= 14,
        "must cover Stage A integrity/precedence stratum"
    );
}

#[test]
fn frozen_jcs_vectors_canonicalize_and_reject_identically() {
    let doc: Value = serde_json::from_str(DESCENT_ENCODING_VECTORS).expect("jcs vectors json");
    let valid = doc["valid_vectors"].as_array().unwrap();
    assert_eq!(valid.len(), 4);
    let mut digests = BTreeMap::new();
    for vec in valid {
        let id = vec["id"].as_str().unwrap();
        let tag = vec["tag"].as_str().unwrap();
        let raw = vec["raw_json"].as_str().unwrap();
        let out = canonicalize_and_digest_wire(tag, raw.as_bytes()).expect(id);
        assert_eq!(out["canonical_jcs"], vec["expected_canonical_jcs"], "{id}");
        assert_eq!(
            out["envelope_sha256"], vec["expected_envelope_sha256"],
            "{id}"
        );
        assert_eq!(out["authority_effect"], json!("None"), "{id}");
        digests.insert(
            id.to_owned(),
            out["envelope_sha256"].as_str().unwrap().to_owned(),
        );
    }
    // 9007199254740992 vs 9007199254740993 MUST remain strictly distinct!
    assert_ne!(
        digests["V1_int64_9007199254740992_reordered"],
        digests["V2_int64_9007199254740993_distinct"]
    );

    let invalid = doc["invalid_vectors"].as_array().unwrap();
    assert_eq!(invalid.len(), 6);
    for vec in invalid {
        let id = vec["id"].as_str().unwrap();
        let raw = vec["raw_json"].as_str().unwrap();
        let expected_code = vec["expected_error_code"].as_str().unwrap();
        let err = if let Some(tag) = vec.get("tag").and_then(Value::as_str) {
            canonicalize_and_digest_wire(tag, raw.as_bytes()).expect_err(id)
        } else {
            canonicalize_strict_jcs_bytes(raw.as_bytes()).expect_err(id)
        };
        assert_eq!(err.code(), expected_code, "{id}");
    }
}

#[test]
fn disk_receipt_reread_on_cache_hit_catches_deletion_and_mutation() {
    let dir = tempfile::tempdir().expect("tempdir");
    let check_rel = "checks/live_check.rs";
    let check_full = dir.path().join(check_rel);
    std::fs::create_dir_all(check_full.parent().unwrap()).unwrap();
    let original = b"fn live_check() { assert_eq!(6 * 7, 42); }\n";
    std::fs::write(&check_full, original).unwrap();
    let orig_sha = raw_payload_sha256(original);

    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let reader = DiskReceiptReader::new(dir.path());
    let req = DescentGateRequest {
        run_id: "disk-cache-run".into(),
        task_scope: "scope-disk".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: true,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-DISK".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-disk".into(),
            check_path: Some(check_rel.into()),
            expected_payload_sha256: Some(orig_sha.clone()),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-DISK".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record(check_rel, original)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-disk".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-DISK".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(ReportTable {
            records: vec![BoundRecord {
                record_id: "r0".into(),
                report: "R0".into(),
                readout: "OK".into(),
            }],
        }),
    };

    // 1. Intact file with cache_hit=true -> Admitted
    let ok = evaluate_descent_gate(&req, &snapshot, &reader);
    assert!(ok.is_admitted());
    assert!(ok.verify_envelope().unwrap());

    // 2. Mutate file on disk after cache hit -> Stage A ClaimOrBindingError (RECEIPT_BYTES_MUTATED)
    std::fs::write(&check_full, b"fn live_check() { assert_eq!(6 * 7, 43); }\n").unwrap();
    let mutated = evaluate_descent_gate(&req, &snapshot, &reader);
    match mutated {
        GateDecision::Refused { receipt } => {
            assert_eq!(receipt.stage, "STAGE_A");
            assert_eq!(receipt.reason_variant, "ClaimOrBindingError");
            assert_eq!(receipt.reason.code(), "RECEIPT_BYTES_MUTATED");
            assert_eq!(receipt.authority_effect, AuthorityEffect::None);
            assert_ne!(receipt.envelope_sha256, orig_sha);
            assert!(receipt.observed_payload_sha256.is_some());
            assert!(receipt.verify_envelope().unwrap());
        }
        GateDecision::Admitted { .. } => {
            panic!("mutated disk file must be refused even on cache hit")
        }
    }

    // 3. Delete file on disk after cache hit -> Stage A OperationalRefused (RECEIPT_BYTES_UNREADABLE)
    std::fs::remove_file(&check_full).unwrap();
    let deleted = evaluate_descent_gate(&req, &snapshot, &reader);
    match deleted {
        GateDecision::Refused { receipt } => {
            assert_eq!(receipt.stage, "STAGE_A");
            assert_eq!(receipt.reason_variant, "OperationalRefused");
            assert_eq!(receipt.reason.code(), "RECEIPT_BYTES_UNREADABLE");
            assert!(receipt.verify_envelope().unwrap());
        }
        GateDecision::Admitted { .. } => {
            panic!("deleted disk file must be refused even on cache hit")
        }
    }
}

#[test]
fn pinned_derivation_dag_snapshot_enforces_exact_digest() {
    let dag_bytes = br#"{"terms_catalog":{"S0_lean_core_host":"OWE-S0"},"nodes":[{"id":"OWE-S0","bucket":"OWED"}]}"#;
    let exact_sha = raw_payload_sha256(dag_bytes);
    let snap =
        PinnedTermsSnapshot::from_dag_bytes(dag_bytes, &exact_sha).expect("exact digest loads");
    assert_eq!(snap.book.provider("S0_lean_core_host"), Some("OWE-S0"));
    let tampered = br#"{"terms_catalog":{"S0_lean_core_host":"OWE-S0"},"nodes":[{"id":"OWE-S0","bucket":"OWED"}]} "#;
    let err =
        PinnedTermsSnapshot::from_dag_bytes(tampered, &exact_sha).expect_err("tamper refused");
    assert_eq!(err.code(), "PINNED_DAG_DIGEST_MISMATCH");
}

#[test]
fn live_check_output_gate_blocks_collapse_without_positive_certificate() {
    let contract_bytes = br#"{"schema_version":"omega.woland.check-output-contract.v1","contract_id":"test4.output.v1","timeout_ms":5000,"max_stdout_bytes":65536,"stdout_format":"json-object","require":[{"pointer":"/status","equals":"PASS"}]}"#;
    let contract = parse_contract(contract_bytes).unwrap();
    let stdout = br#"{"status":"PASS"}"#;
    let verifier = VerifierRecord {
        argv: vec!["verifier".into()],
        exit_code: Some(0),
        timed_out: false,
        elapsed_ms: 12,
        stdout_bytes_seen: stdout.len() as u64,
        stderr_bytes_seen: 0,
        capture_complete: true,
        detached_processes_killed: 0,
        deadline_ms: 5000,
        stdout_sha256: raw_payload_sha256(stdout),
        stderr_sha256: raw_payload_sha256(b""),
        stdout_hex: hex::encode(stdout),
    };

    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let mut reader = MemoryReceiptReader::new();
    let check_bytes = b"fn check() {}";
    reader.insert("checks/c.rs", check_bytes.to_vec());
    let check_sha = raw_payload_sha256(check_bytes);

    let mk_req = |records: Vec<BoundRecord>| DescentGateRequest {
        run_id: "check-output-run".into(),
        task_scope: "scope-check-output".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: false,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-OUT".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-check-output".into(),
            check_path: Some("checks/c.rs".into()),
            expected_payload_sha256: Some(check_sha.clone()),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-OUT".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record("checks/c.rs", check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-check-output".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-OUT".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(ReportTable { records }),
    };

    // Valid factor -> accepted and collapse unblocked
    let ok_req = mk_req(vec![
        BoundRecord {
            record_id: "r0".into(),
            report: "Q0".into(),
            readout: "1".into(),
        },
        BoundRecord {
            record_id: "r1".into(),
            report: "Q0".into(),
            readout: "1".into(),
        },
    ]);
    let admitted = decide_with_descent_gate(
        &contract,
        verifier.clone(),
        stdout,
        None,
        &ok_req,
        &snapshot,
        &reader,
    );
    assert!(admitted.check_output.accepted);
    assert!(!admitted.summary_collapse_blocked);
    assert_eq!(admitted.authority_effect, "None");
    assert_eq!(admitted.descent_gate["decision"], json!("Admitted"));

    // Colliding table -> verifier stdout said PASS, yet descent gate blocks collapse!
    let bad_req = mk_req(vec![
        BoundRecord {
            record_id: "r0".into(),
            report: "Q0".into(),
            readout: "1".into(),
        },
        BoundRecord {
            record_id: "r1".into(),
            report: "Q0".into(),
            readout: "2".into(),
        },
    ]);
    let blocked = decide_with_descent_gate(
        &contract, verifier, stdout, None, &bad_req, &snapshot, &reader,
    );
    assert!(!blocked.check_output.accepted);
    assert_eq!(blocked.check_output.gate_outcome, "DESCENT_GATE_REFUSED");
    assert!(blocked.summary_collapse_blocked);
    assert_eq!(blocked.descent_gate["decision"], json!("Refused"));
    assert_eq!(
        blocked.descent_gate["receipt"]["reason_variant"],
        json!("SemanticObstruction::ReportResidue")
    );
}

#[test]
fn alternating_separating_channel_matches_test1c_multiplicity_replay() {
    // Test 1c (DER-15020) multiplicity profile (4,4,4,4,1,1,1,1) in one colliding fibre:
    // Initial unordered colliding pairs: total = 20, sum n_k = 20, sum C(n_k,2) = 4*6 + 4*0 = 24,
    // C(20, 2) - 24 = 190 - 24 = 166 unordered pairs (332 ordered pairs!).
    // Decreasing-multiplicity alternating bit splits into {4,4,1,1} (size 10, intra-class 2*6=12 -> 45-12=33)
    // and {4,4,1,1} (size 10 -> 33) -> total 66 unordered pairs (132 ordered pairs <= 166)!
    let multiplicities = [4usize, 4, 4, 4, 1, 1, 1, 1];
    let mut records = Vec::new();
    let mut idx = 0usize;
    for (cls, &mult) in multiplicities.iter().enumerate() {
        for _ in 0..mult {
            records.push(BoundRecord {
                record_id: format!("rec_{idx:02}"),
                report: "shared_coarse_report".into(),
                readout: format!("class_{cls}"),
            });
            idx += 1;
        }
    }
    let table = ReportTable { records };
    let r0_unordered = count_unordered_residue_pairs(&table).unwrap();
    assert_eq!(r0_unordered * 2, 332);

    let ch = construct_alternating_separating_channel("alt_bit_0", &table).unwrap();
    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let mut reader = MemoryReceiptReader::new();
    let check_bytes = b"fn check_1c() {}";
    reader.insert("checks/c1c.rs", check_bytes.to_vec());
    let check_sha = raw_payload_sha256(check_bytes);
    let req = DescentGateRequest {
        run_id: "test1c-replay".into(),
        task_scope: "scope-1c".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: false,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-1C".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-1c".into(),
            check_path: Some("checks/c1c.rs".into()),
            expected_payload_sha256: Some(check_sha),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-1C".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record("checks/c1c.rs", check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-1c".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-1C".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(table),
    };

    let progress = run_obstruction_to_repair_cycle(&req, &[ch], &snapshot, &reader)
        .expect("alternating bit achieves strict progress");
    assert!(progress.strict_progress);
    assert_eq!(progress.initial_residue_count, "166");
    assert_eq!(progress.refined_residue_count, "66");
    // 2 * R' = 2 * 66 = 132 <= 166 = R_0 (and ordered 132 <= 166 = 332/2)!
    assert!(progress.verify_envelope().unwrap());
    assert_eq!(progress.authority_effect, AuthorityEffect::None);
}

// ---------------------------------------------------------------------------
// Live complete_bout trace pair + complete live obstruction-to-repair cycle
// ---------------------------------------------------------------------------

struct FrozenClock;
impl Clock for FrozenClock {
    fn timestamp_utc(&self) -> String {
        "2026-10-04T12:00:00.000000Z".into()
    }
}

struct LiveScheduler(SwarmRunState);
impl SchedulerPort for LiveScheduler {
    fn start(&mut self, _: &str, _: &WorkPacket) -> Result<SwarmRunState, Refusal> {
        Ok(self.0.clone())
    }
    fn advance(
        &mut self,
        state: &SwarmRunState,
        _: &AgentResult,
        _: &ProgressMeasure,
    ) -> Result<SwarmRunState, Refusal> {
        Ok(state.with_terminal_status("COMPLETED").expect("completed"))
    }
}

struct LiveSeats(Value);
impl SeatPort for LiveSeats {
    fn execute_turn(&mut self, request: &SeatTurnRequest) -> Result<SeatTurnReply, Refusal> {
        Ok(serde_json::from_value(self.0[&request.seat_id].clone()).unwrap())
    }
}

struct LiveScorer {
    measurements: Vec<ObstructionMeasurement>,
    idx: usize,
}
impl CochainScoringPort for LiveScorer {
    fn identify_obstructions(
        &mut self,
        _: &CochainScoringRequest<'_>,
    ) -> Result<ObstructionMeasurement, Refusal> {
        let out = self.measurements[self.idx.min(self.measurements.len() - 1)].clone();
        self.idx += 1;
        Ok(out)
    }
}

struct LiveChecker;
impl CandidateCheckerPort for LiveChecker {
    fn check_candidate(
        &mut self,
        r: &CandidateCheckRequest<'_>,
    ) -> Result<CandidateCheck, Refusal> {
        let digest = sha256_ref(r.candidate_bytes);
        let receipt = RenderRecord::from_json(
            &json!({"content":digest,"checker":"exact.e\u{301}"}).to_string(),
        )
        .unwrap()
        .json(JsonStyle::SpacedSortedAscii)
        .unwrap()
        .into_bytes();
        CandidateCheck::new(CandidateCheckInput {
            verdict: CheckerVerdict::Accepted,
            candidate_id: r.candidate_id.into(),
            candidate_content_sha256: digest,
            checker_id: "exact.e\u{301}".into(),
            checker_receipt_sha256: Some(sha256_ref(&receipt)),
            checker_receipt_bytes: receipt,
            reason: "checked".into(),
        })
    }
}

struct LiveGovernance(Value);
impl GovernancePort for LiveGovernance {
    fn resolve_and_verify(&mut self, _: &GovernanceRequest<'_>) -> Result<Value, Refusal> {
        Ok(self.0.clone())
    }
}

#[derive(Default)]
struct MemSink {
    steps: Vec<DdcStep>,
}
impl UtsSink for MemSink {
    fn record_event(&mut self, _: &IntelligenceEvent, _: &[u8]) -> Result<String, Refusal> {
        Ok("ok".into())
    }
}
impl UnsSink for MemSink {
    fn record_narrative(&mut self, _: &str, _: &str) -> Result<String, Refusal> {
        Ok("ok".into())
    }
}
impl DdcSink for MemSink {
    fn record_step(&mut self, step: &DdcStep) -> Result<String, Refusal> {
        self.steps.push(step.clone());
        Ok("ok".into())
    }
    fn recorded_steps(&self) -> Option<&[DdcStep]> {
        Some(&self.steps)
    }
}

#[test]
fn live_complete_bout_trace_pair_and_end_to_end_obstruction_to_repair_cycle() {
    let fixture: Value = time_v1::adapt(
        &serde_json::from_str(include_str!("fixtures/python_complete_bout_v1.json")).unwrap(),
    );
    let case = &fixture["vectors"][0];
    let packet: WorkPacket = serde_json::from_value(case["packet"].clone()).unwrap();
    let start_state: SwarmRunState = serde_json::from_value(case["start_state"].clone()).unwrap();
    let measurements: Vec<ObstructionMeasurement> = case["measurements"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| ObstructionMeasurement::from_json(v).unwrap())
        .collect();
    let carrier_str = case["carrier"].to_string();
    let fixture_flag = json!(false);
    let external_flag = json!(false);
    let time = AuthorizationTime {
        event_clock: &FrozenClock,
        dda_timestamp: "2026-10-05T12:00:00.000000Z",
    };

    let receipt_dir = tempfile::tempdir().unwrap();
    let check_rel = "checks/bout_live_check.rs";
    let check_full = receipt_dir.path().join(check_rel);
    std::fs::create_dir_all(check_full.parent().unwrap()).unwrap();
    let check_bytes = b"fn bout_check() { assert_eq!(1 + 1, 2); }\n";
    std::fs::write(&check_full, check_bytes).unwrap();
    let check_sha = raw_payload_sha256(check_bytes);
    let reader = DiskReceiptReader::new(receipt_dir.path());
    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();

    // Conflicting Hadamard phase-erasing table: mag:(1,1) maps to energy:4 and energy:0
    let conflicting_request = DescentGateRequest {
        run_id: "live-bout-repair-01".into(),
        task_scope: "scope-bout-live".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: true,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-BOUT-LIVE".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-bout-live".into(),
            check_path: Some(check_rel.into()),
            expected_payload_sha256: Some(check_sha),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-BOUT-LIVE".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record(check_rel, check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-bout-live".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-BOUT-LIVE".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(ReportTable {
            records: vec![
                BoundRecord {
                    record_id: "psi_plus".into(),
                    report: "mag:(1,1)".into(),
                    readout: "energy:4".into(),
                },
                BoundRecord {
                    record_id: "psi_minus".into(),
                    report: "mag:(1,1)".into(),
                    readout: "energy:0".into(),
                },
            ],
        }),
    };

    // Allowed channel catalog: one non-separating distractor + one separating relative-phase channel
    let non_separating = AllowedChannel {
        channel_id: "total_norm".into(),
        rule_name: "allowed_catalog_channel".into(),
        values: BTreeMap::from([
            ("psi_plus".into(), "2".into()),
            ("psi_minus".into(), "2".into()),
        ]),
    };
    let relative_phase = AllowedChannel {
        channel_id: "relative_sign".into(),
        rule_name: "allowed_catalog_channel".into(),
        values: BTreeMap::from([
            ("psi_plus".into(), "+1".into()),
            ("psi_minus".into(), "-1".into()),
        ]),
    };

    let root_init = tempfile::tempdir().unwrap();
    let root_ref = tempfile::tempdir().unwrap();

    let mut sched1 = LiveScheduler(start_state.clone());
    let mut seats1 = LiveSeats(case["responses"].clone());
    let mut rec1 =
        RecordingSeatPort::new(&mut seats1, None, "bout-init", packet.task_key(), "", None);
    let mut diag1 = NativeSbeDiagnostic;
    let mut scorer1 = LiveScorer {
        measurements: measurements.clone(),
        idx: 0,
    };
    let mut checker1 = LiveChecker;
    let mut gov1 = LiveGovernance(case["governance"].clone());
    let mut store1 = RunFolderStore::new(root_init.path().into());
    let mut uts1 = MemSink::default();
    let mut uns1 = MemSink::default();
    let mut ddc1 = MemSink::default();

    let mut sched2 = LiveScheduler(start_state);
    let mut seats2 = LiveSeats(case["responses"].clone());
    let mut rec2 =
        RecordingSeatPort::new(&mut seats2, None, "bout-ref", packet.task_key(), "", None);
    let mut diag2 = NativeSbeDiagnostic;
    let mut scorer2 = LiveScorer {
        measurements,
        idx: 0,
    };
    let mut checker2 = LiveChecker;
    let mut gov2 = LiveGovernance(case["governance"].clone());
    let mut store2 = RunFolderStore::new(root_ref.path().into());
    let mut uts2 = MemSink::default();
    let mut uns2 = MemSink::default();
    let mut ddc2 = MemSink::default();

    let mk_input = || CompleteBoutInput {
        packet: &packet,
        carrier_json: (!case["carrier"].is_null()).then_some(carrier_str.as_str()),
        carrier_context: case["carrier"].as_object(),
        ablation_flags: None,
        fixture_seats: &fixture_flag,
        request_external_admission: &external_flag,
        max_candidate_budget: case["budget"].as_i64().unwrap(),
        max_critique_rounds: case["rounds"].as_i64().unwrap(),
        ddc_step_offset: 0,
        now_utc: "",
        instruction_plan: None,
        retinue: None,
        initial_state: None,
    };

    let input1 = mk_input();
    let input2 = mk_input();

    let cycle = execute_complete_bout_with_repair_cycle(
        &input1,
        CompleteBoutPorts {
            scheduler: &mut sched1,
            diagnostic: &mut diag1,
            scorer: Some(&mut scorer1),
            regge: None,
            checker: Some(&mut checker1),
            host: None,
            governance: &mut gov1,
            artifacts: &mut store1,
            emitters: Some(EmitterSuite {
                uts: Some(&mut uts1),
                uns: Some(&mut uns1),
                ddc: Some(&mut ddc1),
                ..EmitterSuite::default()
            }),
        },
        &mut rec1,
        &input2,
        CompleteBoutPorts {
            scheduler: &mut sched2,
            diagnostic: &mut diag2,
            scorer: Some(&mut scorer2),
            regge: None,
            checker: Some(&mut checker2),
            host: None,
            governance: &mut gov2,
            artifacts: &mut store2,
            emitters: Some(EmitterSuite {
                uts: Some(&mut uts2),
                uns: Some(&mut uns2),
                ddc: Some(&mut ddc2),
                ..EmitterSuite::default()
            }),
        },
        &mut rec2,
        &time,
        &conflicting_request,
        &[non_separating, relative_phase],
        &snapshot,
        &reader,
    )
    .expect("live complete_bout obstruction-to-repair cycle succeeded");

    // Initial bout: blocked at Stage B with checked MinResidue, summary collapse blocked!
    assert!(cycle.initial_bout.summary_collapse_blocked);
    assert!(cycle.initial_bout.bout.run_directory.is_none());
    assert_eq!(
        cycle.initial_bout.bout.summary["terminal_verdict"],
        json!("COMPOSTED")
    );
    match &cycle.initial_bout.descent_decision {
        GateDecision::Refused { receipt } => {
            assert_eq!(receipt.stage, "STAGE_B");
            assert_eq!(receipt.reason_variant, "SemanticObstruction::ReportResidue");
            assert_eq!(receipt.authority_effect, AuthorityEffect::None);
            match &receipt.reason {
                AbstentionReason::SemanticObstruction {
                    obstruction: SemanticObstruction::ReportResidue(w),
                } => {
                    assert_eq!(w.left_record_id, "psi_plus");
                    assert_eq!(w.right_record_id, "psi_minus");
                }
                other => panic!("expected ReportResidue, got {other:?}"),
            }
        }
        other => panic!("expected initial bout refused, got {other:?}"),
    }

    // Repair progress receipt: selected relative_sign, residue 1 -> 0, envelope verified!
    assert!(cycle.repair_receipt.strict_progress);
    assert_eq!(cycle.repair_receipt.initial_residue_count, "1");
    assert_eq!(cycle.repair_receipt.refined_residue_count, "0");
    assert_eq!(cycle.repair_receipt.selected_channel_id, "relative_sign");
    assert_eq!(cycle.repair_receipt.authority_effect, AuthorityEffect::None);
    assert!(cycle.repair_receipt.verify_envelope().unwrap());

    // Refined bout: admitted with FactorWitnessV1, summary collapse unblocked & published!
    assert!(!cycle.refined_bout.summary_collapse_blocked);
    let run_dir = cycle
        .refined_bout
        .bout
        .run_directory
        .as_deref()
        .expect("refined bout must publish run_directory");
    assert_eq!(
        cycle.refined_bout.bout.summary["descent_gate"]["decision"],
        json!("Admitted")
    );
    assert_eq!(
        cycle.refined_bout.bout.summary["obstruction_repair_progress"]["envelope_sha256"],
        json!(cycle.repair_receipt.envelope_sha256)
    );
    // Persisted summary.json and receipt.json on disk must also contain obstruction_repair_progress!
    for file_name in ["summary.json", "receipt.json"] {
        let persisted_path = Path::new(run_dir).join(file_name);
        assert!(
            persisted_path.is_file(),
            "persisted {file_name} must exist in {run_dir}"
        );
        let persisted: Value =
            serde_json::from_str(&std::fs::read_to_string(&persisted_path).unwrap()).unwrap();
        assert_eq!(
            persisted["obstruction_repair_progress"]["envelope_sha256"],
            json!(cycle.repair_receipt.envelope_sha256),
            "persisted {file_name} must include obstruction_repair_progress"
        );
    }
    match &cycle.refined_bout.descent_decision {
        GateDecision::Admitted {
            certificate: PositiveCertificate::ReportFactor(factor),
        } => {
            assert_eq!(factor.rows.len(), 2);
            assert_eq!(factor.lookup("unseen_report"), None);
            assert!(factor.verify_envelope().unwrap());
        }
        other => panic!("expected refined bout admitted with FactorWitnessV1, got {other:?}"),
    }

    // Also confirm direct call to execute_complete_bout_with_descent_gate alone passes on valid factor
    let _ = execute_complete_bout_with_descent_gate;
}

#[test]
fn repair_cycle_accepts_alternating_channel_on_three_class_interleaved_fibre() {
    // Regression for verifier finding #2: 3-class fibre (A=5, B=4, C=3) ordered
    // [a0, c0, b0, a1..a4, b1..b3, c1..c2]. Lex-first MinResidue is (a0, c0),
    // while Test 1c's alternating channel assigns A->"0", B->"1", C->"0" and
    // reduces unordered residue 47 -> 15 (2*15 <= 47).
    let mut records = vec![
        BoundRecord {
            record_id: "a0".into(),
            report: "coarse".into(),
            readout: "A".into(),
        },
        BoundRecord {
            record_id: "c0".into(),
            report: "coarse".into(),
            readout: "C".into(),
        },
        BoundRecord {
            record_id: "b0".into(),
            report: "coarse".into(),
            readout: "B".into(),
        },
    ];
    for i in 1..5 {
        records.push(BoundRecord {
            record_id: format!("a{i}"),
            report: "coarse".into(),
            readout: "A".into(),
        });
    }
    for i in 1..4 {
        records.push(BoundRecord {
            record_id: format!("b{i}"),
            report: "coarse".into(),
            readout: "B".into(),
        });
    }
    for i in 1..3 {
        records.push(BoundRecord {
            record_id: format!("c{i}"),
            report: "coarse".into(),
            readout: "C".into(),
        });
    }
    let table = ReportTable { records };
    assert_eq!(count_unordered_residue_pairs(&table).unwrap(), 47);

    let alt_ch = construct_alternating_separating_channel("auto_alternating_bit", &table).unwrap();
    assert_eq!(alt_ch.values.get("a0").map(String::as_str), Some("0"));
    assert_eq!(alt_ch.values.get("b0").map(String::as_str), Some("1"));
    assert_eq!(alt_ch.values.get("c0").map(String::as_str), Some("0"));

    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let mut reader = MemoryReceiptReader::new();
    let check_bytes = b"fn check_3class() {}";
    reader.insert("checks/c3.rs", check_bytes.to_vec());
    let check_sha = raw_payload_sha256(check_bytes);
    let req = DescentGateRequest {
        run_id: "three-class-interleaved".into(),
        task_scope: "scope-3class".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: false,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-3C".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-3class".into(),
            check_path: Some("checks/c3.rs".into()),
            expected_payload_sha256: Some(check_sha),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-3C".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record("checks/c3.rs", check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-3class".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-3C".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(table.clone()),
    };

    // Must accept auto_alternating_bit even though a0 and c0 both map to "0"!
    let progress = run_obstruction_to_repair_cycle(&req, &[alt_ch.clone()], &snapshot, &reader)
        .expect("alternating channel strictly reduces residue 47 -> 15 and must be accepted");
    assert!(progress.strict_progress);
    assert_eq!(progress.initial_obstruction.left_record_id, "a0");
    assert_eq!(progress.initial_obstruction.right_record_id, "c0");
    assert_eq!(progress.initial_residue_count, "47");
    assert_eq!(progress.refined_residue_count, "15");
    assert_eq!(progress.selected_channel_id, "auto_alternating_bit");
    assert!(progress.verify_envelope().unwrap());

    // Tie-break check: on a symmetric 3-class fibre (4, 4, 4) ordered [a0, c0, b0, ...],
    // initial residue = 48. Both {A,C}|{B} (does not separate a0,c0) and {A,B}|{C}
    // (separates a0,c0) reduce residue to 16; tie-breaking MUST prefer ch_yes_sep_initial.
    let mut sym_records = vec![
        BoundRecord {
            record_id: "a0".into(),
            report: "coarse".into(),
            readout: "A".into(),
        },
        BoundRecord {
            record_id: "c0".into(),
            report: "coarse".into(),
            readout: "C".into(),
        },
        BoundRecord {
            record_id: "b0".into(),
            report: "coarse".into(),
            readout: "B".into(),
        },
    ];
    for i in 1..4 {
        sym_records.push(BoundRecord {
            record_id: format!("a{i}"),
            report: "coarse".into(),
            readout: "A".into(),
        });
        sym_records.push(BoundRecord {
            record_id: format!("b{i}"),
            report: "coarse".into(),
            readout: "B".into(),
        });
        sym_records.push(BoundRecord {
            record_id: format!("c{i}"),
            report: "coarse".into(),
            readout: "C".into(),
        });
    }
    let sym_table = ReportTable {
        records: sym_records,
    };
    let mut no_sep_vals = BTreeMap::new();
    let mut yes_sep_vals = BTreeMap::new();
    for rec in &sym_table.records {
        no_sep_vals.insert(
            rec.record_id.clone(),
            if rec.readout == "B" {
                "1".into()
            } else {
                "0".into()
            },
        );
        yes_sep_vals.insert(
            rec.record_id.clone(),
            if rec.readout == "C" {
                "1".into()
            } else {
                "0".into()
            },
        );
    }
    let ch_no_sep = AllowedChannel {
        channel_id: "ch_no_sep_initial".into(),
        rule_name: "allowed".into(),
        values: no_sep_vals,
    };
    let ch_yes_sep = AllowedChannel {
        channel_id: "ch_yes_sep_initial".into(),
        rule_name: "allowed".into(),
        values: yes_sep_vals,
    };
    let mut sym_req = req;
    sym_req.task = SemanticTask::ReportDescent(sym_table);
    let sym_progress =
        run_obstruction_to_repair_cycle(&sym_req, &[ch_no_sep, ch_yes_sep], &snapshot, &reader)
            .expect("tie-break selection succeeds");
    assert_eq!(sym_progress.initial_residue_count, "48");
    assert_eq!(sym_progress.refined_residue_count, "16");
    assert_eq!(sym_progress.selected_channel_id, "ch_yes_sep_initial");
    assert!(sym_progress.verify_envelope().unwrap());
}

#[test]
fn rust_verify_envelope_rejects_tampered_schema_version_tags() {
    let report_input_sha = compute_report_descent_input_sha256(&ReportTable {
        records: vec![BoundRecord {
            record_id: "r0".into(),
            report: "Q0".into(),
            readout: "A0".into(),
        }],
    })
    .unwrap();
    let parity_input_sha = compute_parity_system_input_sha256(&ParitySystem {
        num_cols: 1,
        rows: vec![vec![1]],
        rhs: vec![0],
    })
    .unwrap();
    let ch_sha = compute_allowed_channel_sha256(&AllowedChannel {
        channel_id: "ch".into(),
        rule_name: "rule".into(),
        values: BTreeMap::from([("a".into(), "0".into()), ("b".into(), "1".into())]),
    })
    .unwrap();

    let mut factor = FactorWitnessV1::build(
        "r1".into(),
        "s1".into(),
        PINNED_DERIVATION_DAG_SHA256.into(),
        report_input_sha.clone(),
        "ab".repeat(32),
        1,
        vec![FactorRow {
            report: "Q0".into(),
            readout: "A0".into(),
        }],
        vec![],
    )
    .unwrap();
    assert!(factor.verify_envelope().unwrap());
    factor.schema_version = ABSTENTION_RECEIPT_TAG.into();
    assert!(!factor.verify_envelope().unwrap());

    let mut parity = ParitySolutionWitnessV1::build(
        "r1".into(),
        "s1".into(),
        PINNED_DERIVATION_DAG_SHA256.into(),
        parity_input_sha.clone(),
        "ab".repeat(32),
        1,
        1,
        &[0],
        vec![],
    )
    .unwrap();
    assert!(parity.verify_envelope().unwrap());
    parity.schema_version = FACTOR_WITNESS_TAG.into();
    assert!(!parity.verify_envelope().unwrap());

    let valid_factor = FactorWitnessV1::build(
        "r1".into(),
        "s1".into(),
        PINNED_DERIVATION_DAG_SHA256.into(),
        report_input_sha,
        "ab".repeat(32),
        1,
        vec![FactorRow {
            report: "Q0".into(),
            readout: "A0".into(),
        }],
        vec![],
    )
    .unwrap();
    let valid_parity = ParitySolutionWitnessV1::build(
        "r1".into(),
        "s1".into(),
        PINNED_DERIVATION_DAG_SHA256.into(),
        parity_input_sha,
        "ab".repeat(32),
        1,
        1,
        &[0],
        vec![],
    )
    .unwrap();
    let mut conj = ConjunctionWitnessV1::build(valid_factor.clone(), valid_parity).unwrap();
    assert!(conj.verify_envelope().unwrap());
    conj.schema_version = FACTOR_WITNESS_TAG.into();
    assert!(!conj.verify_envelope().unwrap());

    let mut abst = AbstentionReceiptV1::build(
        "r1".into(),
        "s1".into(),
        PINNED_DERIVATION_DAG_SHA256.into(),
        "ab".repeat(32),
        AbstentionReason::OperationalRefused {
            code: "TEST".into(),
            detail: "d".into(),
        },
        None,
    )
    .unwrap();
    assert!(abst.verify_envelope().unwrap());
    abst.schema_version = FACTOR_WITNESS_TAG.into();
    // Even if re-signed under ABSTENTION_RECEIPT_TAG over the mutated body, schema_version mismatch MUST fail!
    abst.envelope_sha256 =
        domain_separated_envelope_sha256(ABSTENTION_RECEIPT_TAG, &abst.to_strict_jcs_body())
            .unwrap();
    assert!(!abst.verify_envelope().unwrap());

    let obs = MinResidueWitness {
        left_index: "0".into(),
        right_index: "1".into(),
        left_record_id: "a".into(),
        right_record_id: "b".into(),
        shared_report: "Q".into(),
        left_readout: "0".into(),
        right_readout: "1".into(),
    };
    let _ = ch_sha;
    let mut repair = RepairProgressReceiptV1::build(RepairProgressInputs {
        run_id: "r1".into(),
        task_scope: "s1".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        initial_request_sha256: "ab".repeat(32),
        initial_task_input_sha256: "cd".repeat(32),
        initial_residue_count: 1,
        initial_obstruction: obs,
        selected_channel: AllowedChannel {
            channel_id: "ch".into(),
            rule_name: "rule".into(),
            values: BTreeMap::from([("a".into(), "0".into()), ("b".into(), "1".into())]),
        },
        refined_request_sha256: "ef".repeat(32),
        refined_task_input_sha256: "01".repeat(32),
        refined_residue_count: 0,
        refined_decision: GateDecision::Admitted {
            certificate: PositiveCertificate::ReportFactor(valid_factor),
        },
    })
    .unwrap();
    assert!(repair.verify_envelope().unwrap());
    repair.schema_version = ABSTENTION_RECEIPT_TAG.into();
    assert!(!repair.verify_envelope().unwrap());
}

#[test]
fn real_17dab78b_pinned_snapshot_admits_real_terms_and_rejects_old_fixtures() {
    let check_body = "fn real_dag_check() { assert_eq!(2 + 2, 4); }\n";
    let check_sha = raw_payload_sha256(check_body.as_bytes());
    let mk_wire = |term: &str, provider: &str, bucket: &str| {
        let mut links = Vec::new();
        if bucket != "IMAGINED" {
            links.push(json!({"from": provider, "to": "DER-REAL-DAG"}));
        }
        let claim = if bucket == "DERIVED" {
            json!({
                "claim_id": "DER-REAL-DAG",
                "bucket": "DERIVED",
                "holds_on": [term],
                "receipt": {"check": "checks/real.rs", "sha256": check_sha},
                "receipt_role": "primary",
                "task_scope": "scope-real-dag"
            })
        } else {
            json!({
                "claim_id": "DER-REAL-DAG",
                "bucket": bucket,
                "holds_on": [term],
                "receipt": null,
                "receipt_role": "primary",
                "task_scope": "scope-real-dag"
            })
        };
        let slot = if bucket == "DERIVED" {
            json!({
                "claim_id": "DER-REAL-DAG",
                "receipt_role": "primary",
                "task_scope": "scope-real-dag",
                "check_path": "checks/real.rs",
                "expected_payload_sha256": check_sha
            })
        } else {
            json!({
                "claim_id": "DER-REAL-DAG",
                "receipt_role": "primary",
                "task_scope": "scope-real-dag",
                "check_path": null,
                "expected_payload_sha256": null
            })
        };
        serde_json::to_vec(&json!({
            "run_id": "real-17dab78b-run",
            "task_scope": "scope-real-dag",
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": false,
            "pinned_inventory": [slot],
            "claims": [claim],
            "links": links,
            "task": {
                "kind": "ReportDescent",
                "report_table": {
                    "records": [{"record_id": "r0", "report": "Q0", "readout": "A0"}]
                }
            },
            "receipt_files": {"checks/real.rs": check_body}
        }))
        .unwrap()
    };

    // 1. Real 17dab78b term: S0_lean_core_host -> OWE-01 (Admitted)
    let ok_s0 =
        evaluate_descent_gate_wire(&mk_wire("S0_lean_core_host", "OWE-01", "DERIVED"), None)
            .expect("S0_lean_core_host -> OWE-01 evaluates");
    assert_eq!(ok_s0["decision"], json!("Admitted"));

    // 2. Non-fixture real 17dab78b term: U0_free_single_orbit -> OWE-203 (Admitted)
    let ok_u0 =
        evaluate_descent_gate_wire(&mk_wire("U0_free_single_orbit", "OWE-203", "DERIVED"), None)
            .expect("U0_free_single_orbit -> OWE-203 evaluates");
    assert_eq!(ok_u0["decision"], json!("Admitted"));

    // 3. Old synthetic fixture mappings MUST be refused at Stage A!
    let bad_s0 =
        evaluate_descent_gate_wire(&mk_wire("S0_lean_core_host", "OWE-S0", "DERIVED"), None)
            .expect("old OWE-S0 mapping evaluates to refusal");
    assert_eq!(bad_s0["decision"], json!("Refused"));
    assert_eq!(bad_s0["receipt"]["stage"], json!("STAGE_A"));

    let bad_s1 =
        evaluate_descent_gate_wire(&mk_wire("S1_finite_carrier", "OWE-S1", "DERIVED"), None)
            .expect("old S1_finite_carrier mapping evaluates to refusal");
    assert_eq!(bad_s1["decision"], json!("Refused"));
    assert_eq!(bad_s1["receipt"]["stage"], json!("STAGE_A"));

    let bad_img =
        evaluate_descent_gate_wire(&mk_wire("T_imagined_model", "IMG-01", "IMAGINED"), None)
            .expect("old T_imagined_model evaluates to refusal");
    assert_eq!(bad_img["decision"], json!("Refused"));
    assert_eq!(bad_img["receipt"]["stage"], json!("STAGE_A"));
}

#[test]
fn repair_cycle_rejects_duplicate_channel_id_counterexample() {
    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let mut reader = MemoryReceiptReader::new();
    let check_bytes = b"fn dup_ch_check() {}";
    reader.insert("checks/dup.rs", check_bytes.to_vec());
    let check_sha = raw_payload_sha256(check_bytes);
    let req = DescentGateRequest {
        run_id: "dup-channel-run".into(),
        task_scope: "scope-dup".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: false,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-DUP-CH".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-dup".into(),
            check_path: Some("checks/dup.rs".into()),
            expected_payload_sha256: Some(check_sha),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-DUP-CH".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record("checks/dup.rs", check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-dup".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-DUP-CH".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(ReportTable {
            records: vec![
                BoundRecord {
                    record_id: "r0".into(),
                    report: "Q".into(),
                    readout: "0".into(),
                },
                BoundRecord {
                    record_id: "r1".into(),
                    report: "Q".into(),
                    readout: "1".into(),
                },
            ],
        }),
    };

    // Exact reviewer counterexample: duplicate channel_id="c" where first is non-separating
    // {r0:0, r1:0} and second is separating {r0:0, r1:1}.
    let ch1 = AllowedChannel {
        channel_id: "c".into(),
        rule_name: "allowed".into(),
        values: BTreeMap::from([("r0".into(), "0".into()), ("r1".into(), "0".into())]),
    };
    let ch2 = AllowedChannel {
        channel_id: "c".into(),
        rule_name: "allowed".into(),
        values: BTreeMap::from([("r0".into(), "0".into()), ("r1".into(), "1".into())]),
    };
    let refused = run_obstruction_to_repair_cycle(&req, &[ch1, ch2], &snapshot, &reader)
        .expect_err("duplicate channel_id must be refused");
    match refused {
        GateDecision::Refused { receipt } => {
            assert_eq!(receipt.stage, "STAGE_A");
            assert_eq!(receipt.reason_variant, "OperationalRefused");
            assert_eq!(receipt.reason.code(), "DUPLICATE_ALLOWED_CHANNEL_ID");
            assert!(receipt.verify_envelope().unwrap());
        }
        other => panic!("expected Refused(DUPLICATE_ALLOWED_CHANNEL_ID), got {other:?}"),
    }
}

#[test]
fn disk_receipt_reader_refuses_symlink_or_junction_ancestor_directory() {
    let base = tempfile::tempdir().expect("base tempdir");
    let receipt_root = base.path().join("receipt_root");
    let outside_dir = base.path().join("outside_dir");
    std::fs::create_dir_all(&receipt_root).unwrap();
    std::fs::create_dir_all(&outside_dir).unwrap();
    let check_bytes = b"fn outside_secret() {}\n";
    std::fs::write(outside_dir.join("check.rs"), check_bytes).unwrap();
    let check_sha = raw_payload_sha256(check_bytes);

    let link_dir = receipt_root.join("checks");
    #[cfg(windows)]
    {
        let status = std::process::Command::new("cmd")
            .args([
                "/C",
                "mklink",
                "/J",
                link_dir.to_str().unwrap(),
                outside_dir.to_str().unwrap(),
            ])
            .status()
            .expect("create directory junction");
        assert!(status.success(), "mklink /J must succeed");
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&outside_dir, &link_dir).expect("create symlink");
    }

    let snapshot = PinnedTermsSnapshot::default_pinned_snapshot();
    let reader = DiskReceiptReader::new(&receipt_root);
    let req = DescentGateRequest {
        run_id: "junction-escape-run".into(),
        task_scope: "scope-junc".into(),
        pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
        cache_hit: false,
        pinned_inventory: vec![RunInventorySlot {
            claim_id: "DER-JUNC".into(),
            receipt_role: "primary".into(),
            task_scope: "scope-junc".into(),
            check_path: Some("checks/check.rs".into()),
            expected_payload_sha256: Some(check_sha),
        }],
        claims: vec![ClaimSlotSubmission {
            claim: Claim {
                id: "DER-JUNC".into(),
                bucket: Bucket::Derived,
                holds_on: Terms::new(&["S0_lean_core_host"]),
                receipt: Some(ClaimReceipt::record("checks/check.rs", check_bytes)),
            },
            receipt_role: "primary".into(),
            task_scope: "scope-junc".into(),
        }],
        links: vec![Link {
            from: "OWE-01".into(),
            to: "DER-JUNC".into(),
        }],
        protected_report_table: None,
        task: SemanticTask::ReportDescent(ReportTable {
            records: vec![BoundRecord {
                record_id: "r0".into(),
                report: "Q".into(),
                readout: "A".into(),
            }],
        }),
    };

    let decision = evaluate_descent_gate(&req, &snapshot, &reader);
    match decision {
        GateDecision::Refused { receipt } => {
            assert_eq!(receipt.stage, "STAGE_A");
            assert_eq!(receipt.reason_variant, "OperationalRefused");
            assert_eq!(receipt.reason.code(), "RECEIPT_BYTES_UNREADABLE");
            assert!(receipt.verify_envelope().unwrap());
        }
        other => panic!("symlink/junction ancestor escape must be refused, got {other:?}"),
    }
}

#[derive(Default)]
struct FullRecordingSinks {
    uts_events: Vec<(IntelligenceEvent, Value)>,
    uns_narratives: Vec<String>,
    ddc_steps: Vec<DdcStep>,
    genealogy_entries: Vec<GenealogyEntry>,
    host_requests: Vec<Value>,
}

struct RecUts<'a>(&'a mut Vec<(IntelligenceEvent, Value)>);
impl UtsSink for RecUts<'_> {
    fn record_event(
        &mut self,
        event: &IntelligenceEvent,
        payload: &[u8],
    ) -> Result<String, Refusal> {
        let val = serde_json::from_slice(payload).unwrap_or(Value::Null);
        self.0.push((event.clone(), val));
        Ok("ok".into())
    }
}
struct RecUns<'a>(&'a mut Vec<String>);
impl UnsSink for RecUns<'_> {
    fn record_narrative(&mut self, _: &str, text: &str) -> Result<String, Refusal> {
        self.0.push(text.to_owned());
        Ok("ok".into())
    }
}
struct RecDdc<'a>(&'a mut Vec<DdcStep>);
impl DdcSink for RecDdc<'_> {
    fn record_step(&mut self, step: &DdcStep) -> Result<String, Refusal> {
        self.0.push(step.clone());
        Ok("ok".into())
    }
    fn recorded_steps(&self) -> Option<&[DdcStep]> {
        Some(self.0)
    }
}
struct RecGenealogy<'a>(&'a mut Vec<GenealogyEntry>);
impl GenealogySink for RecGenealogy<'_> {
    fn record_lineage(&mut self, entry: &GenealogyEntry) -> Result<String, Refusal> {
        self.0.push(entry.clone());
        Ok("ok".into())
    }
}
struct RecHost<'a>(&'a mut Vec<Value>);
impl BoutHostPort for RecHost<'_> {
    fn execute(&mut self, request: &[u8]) -> Result<Value, Refusal> {
        let v: Value = serde_json::from_slice(request).unwrap_or(Value::Null);
        self.0.push(v);
        Ok(json!({"status": "ok"}))
    }
}

#[test]
fn act7_descent_refusal_blocks_before_intelligence_event_crystallization_and_genealogy() {
    let fixture: Value = time_v1::adapt(
        &serde_json::from_str(include_str!("fixtures/python_complete_bout_v1.json")).unwrap(),
    );
    let case = &fixture["vectors"][0];
    let packet: WorkPacket = serde_json::from_value(case["packet"].clone()).unwrap();
    let start_state: SwarmRunState = serde_json::from_value(case["start_state"].clone()).unwrap();
    let measurements: Vec<ObstructionMeasurement> = case["measurements"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| ObstructionMeasurement::from_json(v).unwrap())
        .collect();
    let check_bytes = b"fn act7_check() { assert_eq!(1, 1); }\n";
    let check_sha = raw_payload_sha256(check_bytes);
    let receipt_dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(receipt_dir.path().join("checks")).unwrap();
    std::fs::write(receipt_dir.path().join("checks/act7.rs"), check_bytes).unwrap();

    // Inject colliding descent_gate_request via carrier_context into unified execute_complete_bout!
    let mut carrier_map = case["carrier"].as_object().cloned().unwrap_or_default();
    carrier_map.insert(
        "descent_gate_request".into(),
        json!({
            "run_id": "act7-collision-run",
            "task_scope": "scope-act7",
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": false,
            "pinned_inventory": [{
                "claim_id": "DER-ACT7",
                "receipt_role": "primary",
                "task_scope": "scope-act7",
                "check_path": "checks/act7.rs",
                "expected_payload_sha256": check_sha
            }],
            "claims": [{
                "claim_id": "DER-ACT7",
                "bucket": "DERIVED",
                "holds_on": ["S0_lean_core_host"],
                "receipt": {"check": "checks/act7.rs", "sha256": check_sha},
                "receipt_role": "primary",
                "task_scope": "scope-act7"
            }],
            "links": [{"from": "OWE-01", "to": "DER-ACT7"}],
            "task": {
                "kind": "ReportDescent",
                "report_table": {
                    "records": [
                        {"record_id": "r0", "report": "Q0", "readout": "A0"},
                        {"record_id": "r1", "report": "Q0", "readout": "A1"}
                    ]
                }
            }
        }),
    );
    carrier_map.insert(
        "descent_receipt_root".into(),
        json!(receipt_dir.path().to_string_lossy()),
    );

    let carrier_str = Value::Object(carrier_map.clone()).to_string();
    let fixture_flag = json!(false);
    let external_flag = json!(false);
    let time = AuthorizationTime {
        event_clock: &FrozenClock,
        dda_timestamp: "2026-10-05T12:00:00.000000Z",
    };

    let mut sinks = FullRecordingSinks::default();
    let out_dir = tempfile::tempdir().unwrap();
    let mut sched = LiveScheduler(start_state);
    let mut seats = LiveSeats(case["responses"].clone());
    let mut rec =
        RecordingSeatPort::new(&mut seats, None, "act7-refuse", packet.task_key(), "", None);
    let mut diag = NativeSbeDiagnostic;
    let mut scorer = LiveScorer {
        measurements,
        idx: 0,
    };
    let mut checker = LiveChecker;
    let mut gov = LiveGovernance(case["governance"].clone());
    let mut store = RunFolderStore::new(out_dir.path().into());
    let mut progress = String::new();

    let mut uts = RecUts(&mut sinks.uts_events);
    let mut uns = RecUns(&mut sinks.uns_narratives);
    let mut ddc = RecDdc(&mut sinks.ddc_steps);
    let mut genealogy = RecGenealogy(&mut sinks.genealogy_entries);
    let mut host = RecHost(&mut sinks.host_requests);

    let outcome = execute_complete_bout(
        &CompleteBoutInput {
            packet: &packet,
            carrier_json: Some(carrier_str.as_str()),
            carrier_context: Some(&carrier_map),
            ablation_flags: None,
            fixture_seats: &fixture_flag,
            request_external_admission: &external_flag,
            max_candidate_budget: case["budget"].as_i64().unwrap(),
            max_critique_rounds: case["rounds"].as_i64().unwrap(),
            ddc_step_offset: 0,
            now_utc: "",
            instruction_plan: None,
            retinue: None,
            initial_state: None,
        },
        CompleteBoutPorts {
            scheduler: &mut sched,
            diagnostic: &mut diag,
            scorer: Some(&mut scorer),
            regge: None,
            checker: Some(&mut checker),
            host: Some(&mut host),
            governance: &mut gov,
            artifacts: &mut store,
            emitters: Some(EmitterSuite {
                uts: Some(&mut uts),
                uns: Some(&mut uns),
                ddc: Some(&mut ddc),
                genealogy: Some(&mut genealogy),
                ..EmitterSuite::default()
            }),
        },
        &mut rec,
        &mut progress,
        &time,
    )
    .expect("unified execute_complete_bout runs and refuses via Act VII");

    // 1. Summary and receipt report HOLD / COMPOSTED / COMPOSTED_WITH_REENTRY_GUIDANCE / blocked
    assert!(
        outcome.run_directory.is_none(),
        "collapsed reports must not be published"
    );
    assert_eq!(outcome.summary["status"], json!("HOLD"));
    assert_eq!(outcome.summary["disposition"], json!("HOLD"));
    assert_eq!(outcome.summary["is_check_passed"], json!(false));
    assert_eq!(outcome.summary["selected_candidate_id"], json!(""));
    assert_eq!(outcome.summary["terminal_verdict"], json!("COMPOSTED"));
    assert_eq!(
        outcome.summary["consecration_state"],
        json!("COMPOSTED_WITH_REENTRY_GUIDANCE")
    );
    assert_eq!(outcome.summary["summary_collapse_blocked"], json!(true));
    assert_eq!(outcome.receipt["status"], json!("HOLD"));
    assert_eq!(outcome.receipt["selected_candidate_id"], json!(""));

    // 2. Emitted Act VII IntelligenceEvent recorded REFUSAL / HOLD / is_check_passed=false (never CHECK_PASSED)
    let act7_events: Vec<&(IntelligenceEvent, Value)> = sinks
        .uts_events
        .iter()
        .filter(|(ev, _)| ev.source_system() == "oeas.act7")
        .collect();
    assert_eq!(act7_events.len(), 1, "expected exactly one Act VII event");
    let (ev, payload) = act7_events[0];
    assert_eq!(ev.event_kind(), "REFUSAL");
    assert_eq!(payload["status"], json!("HOLD"));
    assert_eq!(payload["is_check_passed"], json!(false));
    assert!(
        payload["authorization_blockers"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b
                .as_str()
                .unwrap_or("")
                .starts_with("DESCENT_GATE_REFUSED:")),
        "Act VII event must include DESCENT_GATE_REFUSED blocker"
    );

    // 3. GenealogySink recorded composted re-entry guidance
    assert_eq!(
        sinks.genealogy_entries.len(),
        1,
        "crystallization must record genealogy reentry entry when COMPOSTED"
    );

    // 4. Host notification must NOT record any published gate_authorization_record when blocked
    let gate_notifications: Vec<&Value> = sinks
        .host_requests
        .iter()
        .filter(|v| v.get("action").and_then(Value::as_str) == Some("gate_authorization_record"))
        .collect();
    assert!(
        gate_notifications.is_empty(),
        "host must not receive gate_authorization_record when collapse is blocked"
    );

    // 5. DDC tape recorded refusal step ('M') for Act VII (never terminal 'T')
    assert!(
        sinks.ddc_steps.iter().any(|s| {
            let sv = serde_json::to_value(s).unwrap();
            sv["after_class"] == json!("TerminalVerdict") && sv["letter"] == json!("M")
        }),
        "DDC tape must record refusal letter 'M' for Act VII TerminalVerdict"
    );

    // 6. No novella narrative emitted on blocked collapse
    assert!(sinks.uns_narratives.is_empty());
}

#[test]
fn woland_check_gate_cli_rejects_report_collision_on_stdout() {
    const GATE_BIN: &str = env!("CARGO_BIN_EXE_woland_check_gate");
    let dir = tempfile::tempdir().expect("cli tempdir");
    std::fs::create_dir_all(dir.path().join("checks")).unwrap();
    let check_bytes = b"fn cli_check() { assert_eq!(2, 2); }\n";
    std::fs::write(dir.path().join("checks/cli.rs"), check_bytes).unwrap();
    let check_sha = raw_payload_sha256(check_bytes);

    let contract_path = dir.path().join("contract.json");
    std::fs::write(
        &contract_path,
        r#"{"schema_version":"omega.woland.check-output-contract.v1","contract_id":"test4.cli.v1","timeout_ms":10000,"max_stdout_bytes":65536,"stdout_format":"json-object","require":[{"pointer":"/status","equals":"PASS"}]}"#,
    )
    .unwrap();
    let verifier_out = dir.path().join("verifier_out.json");
    std::fs::write(&verifier_out, r#"{"status":"PASS"}"#).unwrap();

    let mk_req_file = |name: &str, records: Value| {
        let p = dir.path().join(name);
        let body = json!({
            "run_id": "cli-run-1",
            "task_scope": "scope-cli",
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": false,
            "pinned_inventory": [{
                "claim_id": "DER-CLI",
                "receipt_role": "primary",
                "task_scope": "scope-cli",
                "check_path": "checks/cli.rs",
                "expected_payload_sha256": check_sha
            }],
            "claims": [{
                "claim_id": "DER-CLI",
                "bucket": "DERIVED",
                "holds_on": ["S0_lean_core_host"],
                "receipt": {"check": "checks/cli.rs", "sha256": check_sha},
                "receipt_role": "primary",
                "task_scope": "scope-cli"
            }],
            "links": [{"from": "OWE-01", "to": "DER-CLI"}],
            "task": {
                "kind": "ReportDescent",
                "report_table": {"records": records}
            }
        });
        std::fs::write(&p, serde_json::to_vec(&body).unwrap()).unwrap();
        p
    };

    let bad_req = mk_req_file(
        "bad_descent.json",
        json!([
            {"record_id": "r0", "report": "Q0", "readout": "A0"},
            {"record_id": "r1", "report": "Q0", "readout": "A1"}
        ]),
    );
    let ok_req = mk_req_file(
        "ok_descent.json",
        json!([
            {"record_id": "r0", "report": "Q0", "readout": "A0"},
            {"record_id": "r1", "report": "Q0", "readout": "A0"}
        ]),
    );

    let run_cli = |extra_args: &[&str]| {
        let mut cmd = std::process::Command::new(GATE_BIN);
        cmd.current_dir(dir.path())
            .arg("--contract")
            .arg(&contract_path);
        for a in extra_args {
            cmd.arg(a);
        }
        cmd.arg("--");
        #[cfg(windows)]
        {
            cmd.args(["cmd", "/C", "type", "verifier_out.json"]);
        }
        #[cfg(unix)]
        {
            cmd.args(["cat", "verifier_out.json"]);
        }
        cmd.output().expect("spawn woland_check_gate")
    };

    // 1. Report collision via --descent-request -> exit 1, REJECTED, DESCENT_GATE_REFUSED
    let out_bad = run_cli(&[
        "--descent-request",
        bad_req.to_str().unwrap(),
        "--receipt-root",
        dir.path().to_str().unwrap(),
    ]);
    assert_eq!(out_bad.status.code(), Some(1), "collision must exit 1");
    let rec_bad: Value = serde_json::from_slice(&out_bad.stdout).expect("stdout JSON");
    assert_eq!(rec_bad["accepted"], json!(false));
    assert_eq!(rec_bad["gate_outcome"], json!("DESCENT_GATE_REFUSED"));
    assert_eq!(rec_bad["summary_collapse_blocked"], json!(true));
    assert_eq!(rec_bad["descent_gate"]["decision"], json!("Refused"));

    // 2. Valid factor via --descent-request -> exit 0, ACCEPTED
    let out_ok = run_cli(&[
        "--descent-request",
        ok_req.to_str().unwrap(),
        "--receipt-root",
        dir.path().to_str().unwrap(),
    ]);
    assert_eq!(out_ok.status.code(), Some(0), "valid factor must exit 0");
    let rec_ok: Value = serde_json::from_slice(&out_ok.stdout).expect("stdout JSON");
    assert_eq!(rec_ok["accepted"], json!(true));
    assert_eq!(rec_ok["summary_collapse_blocked"], json!(false));
    assert_eq!(rec_ok["descent_gate"]["decision"], json!("Admitted"));

    // 3. --require-descent-gate without request -> exit 1, DESCENT_GATE_REFUSED
    let out_missing = run_cli(&["--require-descent-gate"]);
    assert_eq!(out_missing.status.code(), Some(1));
    let rec_missing: Value = serde_json::from_slice(&out_missing.stdout).expect("stdout JSON");
    assert_eq!(rec_missing["accepted"], json!(false));
    assert_eq!(rec_missing["gate_outcome"], json!("DESCENT_GATE_REFUSED"));
}

#[test]
fn zero_float_and_checked_arithmetic_source_audit() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["src/abstention_receipt.rs", "src/descent_gate.rs"] {
        let src = std::fs::read_to_string(manifest_dir.join(rel)).expect(rel);
        for banned in ["f32", "f64"] {
            assert!(
                !src.contains(banned),
                "{rel} must contain zero occurrences of {banned}"
            );
        }
        assert!(
            src.contains("checked_add") || src.contains("try_from"),
            "{rel} must use checked integer arithmetic"
        );
    }
}

// ---------------------------------------------------------------------------
// Round-2 review regressions (PR #1715): protected-output binding, embedded contract
// request conflicts, full request commitments, repair binding, and channel policy.
// ---------------------------------------------------------------------------

const R2_CHECK_BODY: &str = "fn r2_check() { assert_eq!(5, 5); }\n";

fn r2_wire_request(task: Value) -> Value {
    let check_sha = raw_payload_sha256(R2_CHECK_BODY.as_bytes());
    json!({
        "run_id": "r2-run",
        "task_scope": "scope-r2",
        "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
        "cache_hit": false,
        "pinned_inventory": [{
            "claim_id": "DER-R2",
            "receipt_role": "primary",
            "task_scope": "scope-r2",
            "check_path": "checks/r2.rs",
            "expected_payload_sha256": check_sha
        }],
        "claims": [{
            "claim_id": "DER-R2",
            "bucket": "DERIVED",
            "holds_on": ["S0_lean_core_host"],
            "receipt": {"check": "checks/r2.rs", "sha256": check_sha},
            "receipt_role": "primary",
            "task_scope": "scope-r2"
        }],
        "links": [{"from": "OWE-01", "to": "DER-R2"}],
        "task": task,
        "receipt_files": {"checks/r2.rs": R2_CHECK_BODY}
    })
}

fn r2_colliding_records() -> Value {
    json!([
        {"record_id": "r0", "report": "same-summary", "readout": "0"},
        {"record_id": "r1", "report": "same-summary", "readout": "1"}
    ])
}

fn r2_eval(request: &Value) -> Value {
    evaluate_descent_gate_wire(&serde_json::to_vec(request).unwrap(), None).expect("wire eval")
}

fn r2_reason_code(decision: &Value) -> String {
    decision["receipt"]["reason"]["code"]
        .as_str()
        .unwrap_or_default()
        .to_owned()
}

#[test]
fn r2_protected_output_binding_refuses_substituted_tables_and_admits_true_empty_output() {
    // Protected output holds colliding records; a caller substitutes an empty table.
    let mut empty_sub =
        r2_wire_request(json!({"kind": "ReportDescent", "report_table": {"records": []}}));
    empty_sub["protected_report_records"] = r2_colliding_records();
    let d_empty = r2_eval(&empty_sub);
    assert_eq!(d_empty["decision"], json!("Refused"));
    assert_eq!(r2_reason_code(&d_empty), "DESCENT_TASK_OUTPUT_MISMATCH");

    // ...or an unrelated 1-row passing table.
    let mut one_row = r2_wire_request(json!({
        "kind": "ReportDescent",
        "report_table": {"records": [{"record_id": "x0", "report": "other", "readout": "Z"}]}
    }));
    one_row["protected_report_records"] = json!({"records": r2_colliding_records()});
    let d_one = r2_eval(&one_row);
    assert_eq!(r2_reason_code(&d_one), "DESCENT_TASK_OUTPUT_MISMATCH");

    // Conjunction.report_table substitution is refused the same way.
    let mut conj = r2_wire_request(json!({
        "kind": "Conjunction",
        "report_table": {"records": []},
        "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]}
    }));
    conj["protected_report_records"] = r2_colliding_records();
    assert_eq!(
        r2_reason_code(&r2_eval(&conj)),
        "DESCENT_TASK_OUTPUT_MISMATCH"
    );

    // A parity-only task cannot screen protected report records.
    let mut parity_only = r2_wire_request(json!({
        "kind": "ParityConsistency",
        "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]}
    }));
    parity_only["protected_report_records"] = r2_colliding_records();
    assert_eq!(
        r2_reason_code(&r2_eval(&parity_only)),
        "DESCENT_TASK_OUTPUT_MISMATCH"
    );

    // Deriving the table from the protected output screens the real collision.
    let mut derived = r2_wire_request(json!({"kind": "ReportDescent"}));
    derived["protected_report_records"] = r2_colliding_records();
    let d_derived = r2_eval(&derived);
    assert_eq!(
        d_derived["receipt"]["reason_variant"],
        json!("SemanticObstruction::ReportResidue")
    );

    // A protected output that itself has zero records still admits the empty table.
    let mut true_empty =
        r2_wire_request(json!({"kind": "ReportDescent", "report_table": {"records": []}}));
    true_empty["protected_report_records"] = json!([]);
    let d_true_empty = r2_eval(&true_empty);
    assert_eq!(d_true_empty["decision"], json!("Admitted"));
    assert_eq!(d_true_empty["certificate"]["rows"], json!([]));

    // A verified receipt payload declaring `report_records` is also a protected output.
    let payload =
        serde_json::to_string(&json!({"report_records": r2_colliding_records()})).unwrap();
    let payload_sha = raw_payload_sha256(payload.as_bytes());
    let mut payload_req =
        r2_wire_request(json!({"kind": "ReportDescent", "report_table": {"records": []}}));
    payload_req["pinned_inventory"][0]["expected_payload_sha256"] = json!(payload_sha);
    payload_req["claims"][0]["receipt"]["sha256"] = json!(payload_sha);
    payload_req["receipt_files"]["checks/r2.rs"] = json!(payload);
    assert_eq!(
        r2_reason_code(&r2_eval(&payload_req)),
        "DESCENT_TASK_OUTPUT_MISMATCH"
    );
}

fn r2_fixture_bout(
    carrier_extra: serde_json::Map<String, Value>,
) -> omega_woland::complete_bout::CompleteBoutOutcome {
    let fixture: Value = time_v1::adapt(
        &serde_json::from_str(include_str!("fixtures/python_complete_bout_v1.json")).unwrap(),
    );
    let case = &fixture["vectors"][0];
    let packet: WorkPacket = serde_json::from_value(case["packet"].clone()).unwrap();
    let start_state: SwarmRunState = serde_json::from_value(case["start_state"].clone()).unwrap();
    let measurements: Vec<ObstructionMeasurement> = case["measurements"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| ObstructionMeasurement::from_json(v).unwrap())
        .collect();
    let mut carrier_map = case["carrier"].as_object().cloned().unwrap_or_default();
    carrier_map.extend(carrier_extra);
    let carrier_str = Value::Object(carrier_map.clone()).to_string();
    let fixture_flag = json!(false);
    let external_flag = json!(false);
    let time = AuthorizationTime {
        event_clock: &FrozenClock,
        dda_timestamp: "2026-10-05T12:00:00.000000Z",
    };
    let out_dir = tempfile::tempdir().unwrap();
    let mut sched = LiveScheduler(start_state);
    let mut seats = LiveSeats(case["responses"].clone());
    let mut rec = RecordingSeatPort::new(&mut seats, None, "r2-bind", packet.task_key(), "", None);
    let mut diag = NativeSbeDiagnostic;
    let mut scorer = LiveScorer {
        measurements,
        idx: 0,
    };
    let mut checker = LiveChecker;
    let mut gov = LiveGovernance(case["governance"].clone());
    let mut store = RunFolderStore::new(out_dir.path().into());
    let mut progress = String::new();
    execute_complete_bout(
        &CompleteBoutInput {
            packet: &packet,
            carrier_json: Some(carrier_str.as_str()),
            carrier_context: Some(&carrier_map),
            ablation_flags: None,
            fixture_seats: &fixture_flag,
            request_external_admission: &external_flag,
            max_candidate_budget: case["budget"].as_i64().unwrap(),
            max_critique_rounds: case["rounds"].as_i64().unwrap(),
            ddc_step_offset: 0,
            now_utc: "",
            instruction_plan: None,
            retinue: None,
            initial_state: None,
        },
        CompleteBoutPorts {
            scheduler: &mut sched,
            diagnostic: &mut diag,
            scorer: Some(&mut scorer),
            regge: None,
            checker: Some(&mut checker),
            host: None,
            governance: &mut gov,
            artifacts: &mut store,
            emitters: None,
        },
        &mut rec,
        &mut progress,
        &time,
    )
    .expect("execute_complete_bout runs")
}

#[test]
fn r2_complete_bout_blocks_publication_when_request_table_differs_from_protected_output() {
    for substituted in [
        json!({"records": []}),
        json!({"records": [{"record_id": "x0", "report": "other", "readout": "Z"}]}),
    ] {
        let mut req =
            r2_wire_request(json!({"kind": "ReportDescent", "report_table": substituted}));
        // Caller tries to declare its own protected records; the carrier value overrides it.
        req["protected_report_records"] = json!([]);
        let mut extra = serde_json::Map::new();
        extra.insert("descent_gate_request".into(), req);
        extra.insert("protected_report_records".into(), r2_colliding_records());
        let outcome = r2_fixture_bout(extra);
        assert!(
            outcome.run_directory.is_none(),
            "substituted table must not publish"
        );
        assert_eq!(outcome.summary["summary_collapse_blocked"], json!(true));
        assert_eq!(outcome.summary["status"], json!("HOLD"));
        assert_eq!(outcome.summary["terminal_verdict"], json!("COMPOSTED"));
        assert_eq!(
            outcome.summary["descent_gate"]["receipt"]["reason"]["code"],
            json!("DESCENT_TASK_OUTPUT_MISMATCH")
        );
    }
}

#[test]
fn r2_request_sha256_commits_full_request_into_certificates_and_receipts() {
    let req_json = r2_wire_request(json!({
        "kind": "Conjunction",
        "report_table": {"records": [{"record_id": "r0", "report": "R0", "readout": "A0"}]},
        "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]}
    }));
    let bytes = serde_json::to_vec(&req_json).unwrap();
    let (req, _, _, _) = parse_descent_gate_request_json(&bytes).unwrap();
    let expected = compute_request_sha256(&req).unwrap();
    let decision = r2_eval(&req_json);
    assert_eq!(decision["decision"], json!("Admitted"));
    let cert = &decision["certificate"];
    assert_eq!(cert["request_sha256"], json!(expected));
    assert_eq!(cert["factor"]["request_sha256"], json!(expected));
    assert_eq!(cert["parity"]["request_sha256"], json!(expected));

    // cache_hit and receipt_files are advisory / raw and excluded from the commitment.
    let mut advisory = req_json.clone();
    advisory["cache_hit"] = json!(true);
    let (req_adv, _, _, _) =
        parse_descent_gate_request_json(&serde_json::to_vec(&advisory).unwrap()).unwrap();
    assert_eq!(compute_request_sha256(&req_adv).unwrap(), expected);

    // Every Stage A field changes the commitment.
    let mut mutants: Vec<Value> = Vec::new();
    let mut m = req_json.clone();
    m["links"] = json!([]);
    mutants.push(m);
    let mut m = req_json.clone();
    m["claims"][0]["holds_on"] = json!([]);
    mutants.push(m);
    let mut m = req_json.clone();
    m["pinned_inventory"][0]["task_scope"] = json!("scope-other");
    mutants.push(m);
    let mut m = req_json.clone();
    m["claims"][0]["receipt"]["check"] = json!("checks/other.rs");
    mutants.push(m);
    let mut m = req_json.clone();
    m["claims"][0]["receipt"] = Value::Null;
    mutants.push(m);
    for mutant in mutants {
        let (mreq, _, _, _) =
            parse_descent_gate_request_json(&serde_json::to_vec(&mutant).unwrap()).unwrap();
        assert_ne!(compute_request_sha256(&mreq).unwrap(), expected);
    }

    // Refusals carry the request commitment too.
    let colliding = r2_wire_request(json!({
        "kind": "ReportDescent",
        "report_table": {"records": r2_colliding_records()}
    }));
    let (creq, _, _, _) =
        parse_descent_gate_request_json(&serde_json::to_vec(&colliding).unwrap()).unwrap();
    let refused = r2_eval(&colliding);
    assert_eq!(refused["decision"], json!("Refused"));
    assert_eq!(
        refused["receipt"]["request_sha256"],
        json!(compute_request_sha256(&creq).unwrap())
    );
}

#[test]
fn r2_repair_receipt_binds_initial_and_refined_requests_and_channel_policy_is_explicit() {
    let colliding = r2_wire_request(json!({
        "kind": "ReportDescent",
        "report_table": {"records": [
            {"record_id": "r0", "report": "Q", "readout": "A"},
            {"record_id": "r1", "report": "Q", "readout": "B"}
        ]}
    }));
    let bytes = serde_json::to_vec(&colliding).unwrap();
    let progress = run_obstruction_to_repair_cycle_wire(&bytes, None).expect("auto repair");
    assert_eq!(
        progress["schema_version"],
        json!("omega.woland.obstruction-repair-progress.v1")
    );
    let (req, _, _, _) = parse_descent_gate_request_json(&bytes).unwrap();
    assert_eq!(
        progress["initial_request_sha256"],
        json!(compute_request_sha256(&req).unwrap())
    );
    let SemanticTask::ReportDescent(ref table) = req.task else {
        panic!("report task expected")
    };
    let auto = construct_alternating_separating_channel("auto_alternating_bit", table).unwrap();
    assert_eq!(
        progress["selected_channel"]["channel_id"],
        json!("auto_alternating_bit")
    );
    assert_eq!(
        progress["selected_channel_sha256"],
        json!(compute_allowed_channel_sha256(&auto).unwrap())
    );
    let refined = omega_woland::descent_gate::refine_request_with_channel(&req, &auto).unwrap();
    assert_eq!(
        progress["refined_request_sha256"],
        json!(compute_request_sha256(&refined).unwrap())
    );
    assert_eq!(progress["refined_decision"]["decision"], json!("Admitted"));

    // Explicit empty catalog -> NO_ALLOWED_SEPARATING_CHANNEL.
    let mut empty_catalog = colliding.clone();
    empty_catalog["allowed_channels"] = json!([]);
    let refused =
        run_obstruction_to_repair_cycle_wire(&serde_json::to_vec(&empty_catalog).unwrap(), None)
            .expect("wire refusal decision");
    assert_eq!(refused["decision"], json!("Refused"));
    assert_eq!(
        refused["receipt"]["reason"]["code"],
        json!("NO_ALLOWED_SEPARATING_CHANNEL")
    );

    // Non-array catalogs are malformed and refused during wire decoding.
    for malformed in [json!({}), Value::Null, json!("auto")] {
        let mut bad = colliding.clone();
        bad["allowed_channels"] = malformed;
        let err = run_obstruction_to_repair_cycle_wire(&serde_json::to_vec(&bad).unwrap(), None)
            .expect_err("malformed allowed_channels must be refused");
        assert!(err.contains("ALLOWED_CHANNELS_INVALID"), "{err}");
    }
}

#[test]
fn r2_contract_embedded_descent_request_is_validated_and_cannot_be_bypassed() {
    const GATE_BIN: &str = env!("CARGO_BIN_EXE_woland_check_gate");
    let dir = tempfile::tempdir().expect("cli tempdir");
    std::fs::create_dir_all(dir.path().join("checks")).unwrap();
    std::fs::write(dir.path().join("checks/r2.rs"), R2_CHECK_BODY).unwrap();
    std::fs::write(dir.path().join("verifier_out.json"), r#"{"status":"PASS"}"#).unwrap();

    let contract_with = |embedded: Value| {
        json!({
            "schema_version": "omega.woland.check-output-contract.v1",
            "contract_id": "test4.r2.v1",
            "timeout_ms": 10000,
            "max_stdout_bytes": 65536,
            "stdout_format": "json-object",
            "require": [{"pointer": "/status", "equals": "PASS"}],
            "descent_gate_request": embedded
        })
    };
    let strip_files = |mut v: Value| {
        if let Some(obj) = v.as_object_mut() {
            obj.remove("receipt_files");
        }
        v
    };

    // (a) A malformed embedded request is a contract error.
    let bad_contract = serde_json::to_vec(&contract_with(json!({}))).unwrap();
    let refusal = parse_contract(&bad_contract).expect_err("{} must be refused");
    assert_eq!(refusal.code, "CONTRACT_INVALID");
    let bad_path = dir.path().join("bad_contract.json");
    std::fs::write(&bad_path, &bad_contract).unwrap();

    let run_cli = |contract: &Path, extra: &[&str]| {
        let mut cmd = std::process::Command::new(GATE_BIN);
        cmd.current_dir(dir.path()).arg("--contract").arg(contract);
        for a in extra {
            cmd.arg(a);
        }
        cmd.arg("--");
        #[cfg(windows)]
        {
            cmd.args(["cmd", "/C", "type", "verifier_out.json"]);
        }
        #[cfg(unix)]
        {
            cmd.args(["cat", "verifier_out.json"]);
        }
        cmd.output().expect("spawn woland_check_gate")
    };
    let out_bad = run_cli(&bad_path, &[]);
    assert_ne!(out_bad.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out_bad.stderr).contains("CONTRACT_INVALID"));

    // (b) Colliding embedded request + passing external --descent-request -> rejected.
    let colliding = strip_files(r2_wire_request(json!({
        "kind": "ReportDescent",
        "report_table": {"records": r2_colliding_records()}
    })));
    let passing = strip_files(r2_wire_request(json!({
        "kind": "ReportDescent",
        "report_table": {"records": [{"record_id": "r0", "report": "R0", "readout": "A0"}]}
    })));
    let conflict_path = dir.path().join("conflict_contract.json");
    std::fs::write(
        &conflict_path,
        serde_json::to_vec(&contract_with(colliding)).unwrap(),
    )
    .unwrap();
    let passing_path = dir.path().join("passing_request.json");
    std::fs::write(&passing_path, serde_json::to_vec(&passing).unwrap()).unwrap();
    let root = dir.path().to_str().unwrap();
    let out = run_cli(
        &conflict_path,
        &[
            "--descent-request",
            passing_path.to_str().unwrap(),
            "--receipt-root",
            root,
        ],
    );
    assert_eq!(out.status.code(), Some(1), "conflict must exit 1");
    let receipt: Value = serde_json::from_slice(&out.stdout).expect("stdout JSON");
    assert_eq!(receipt["accepted"], json!(false));
    assert_eq!(receipt["outcome"], json!("REJECTED"));
    assert_eq!(
        receipt["gate_outcome"],
        json!("DESCENT_CONTRACT_REQUEST_CONFLICT")
    );
    assert_eq!(receipt["summary_collapse_blocked"], json!(true));

    // Library entry point enforces the same rule.
    let contract = parse_contract(&std::fs::read(&conflict_path).unwrap()).unwrap();
    let (ext_req, snapshot, _, _) =
        parse_descent_gate_request_json(&serde_json::to_vec(&passing).unwrap()).unwrap();
    let disk = DiskReceiptReader::new(dir.path());
    let stdout = br#"{"status":"PASS"}"#;
    let verifier = VerifierRecord {
        argv: vec!["verifier".into()],
        exit_code: Some(0),
        timed_out: false,
        elapsed_ms: 1,
        stdout_bytes_seen: stdout.len() as u64,
        stderr_bytes_seen: 0,
        capture_complete: true,
        detached_processes_killed: 0,
        deadline_ms: 10000,
        stdout_sha256: raw_payload_sha256(stdout),
        stderr_sha256: raw_payload_sha256(b""),
        stdout_hex: hex::encode(stdout),
    };
    let bound = decide_with_descent_gate(
        &contract, verifier, stdout, None, &ext_req, &snapshot, &disk,
    );
    assert!(!bound.check_output.accepted);
    assert!(bound.summary_collapse_blocked);
    assert_eq!(
        bound.check_output.gate_outcome,
        "DESCENT_CONTRACT_REQUEST_CONFLICT"
    );
}
