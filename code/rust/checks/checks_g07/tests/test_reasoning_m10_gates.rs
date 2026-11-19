//! Integration checks for Milestone 10 (`DER-13002..13005`, `OWE-11000`, `OWE-11001`):
//! `SummarySufficiency`, `ContextualInconsistency`, `JointErrorLineage`, and
//! `omega_solvers_terms_gate_bench`.

use omega_codex_kernels::spine::information::contextual_inconsistency::{
    decide_claim_book, is_locally_consistent, is_pairwise_consistent, three_context_xor_cycle,
    BookDecision, ClaimContext,
};
use omega_codex_kernels::spine::information::joint_error_lineage::{
    custody_verified_witness_count, effective_pair_witness_count, lineage_matches_log,
    product_dist, rat_frac, shared_upstream_dist, CustodyEvent,
};
use omega_codex_kernels::spine::information::observation_identity::{witness_count, Report};
use omega_codex_kernels::spine::information::omega_solvers_terms_gate_bench::{
    evaluate_guarded_query, sha256_hex, verify_claim_terms_and_receipts, Claim, GateRefusal,
    NodeBucket, Receipt, Terms,
};
use omega_codex_kernels::spine::information::summary_sufficiency::{
    evaluate_from_summary, SummaryRefusal,
};

#[test]
fn summary_sufficiency_admits_quotient_and_refuses_lossy_summary() {
    // Raw states 0..4; parity summary x % 2 is sufficient for query (x % 2) * 10
    assert_eq!(
        evaluate_from_summary(4, |x| x % 2, |x| (x % 2) * 10, &1),
        Ok(10)
    );
    // Parity summary x % 2 is NOT sufficient for threshold query (x >= 2): states 0 and 2 collide!
    assert_eq!(
        evaluate_from_summary(4, |x| x % 2, |x| usize::from(x >= 2), &0),
        Err(SummaryRefusal::InsufficientSummary {
            witness_left: 0,
            witness_right: 2,
        })
    );
}

#[test]
fn contextual_inconsistency_catches_pairwise_consistent_xor_cycle() {
    let book = three_context_xor_cycle();
    assert!(is_locally_consistent(3, &book));
    assert!(is_pairwise_consistent(3, &book));
    assert_eq!(
        decide_claim_book(3, &book),
        BookDecision::RefusedGlobalObstruction {
            pairwise_consistent: true
        }
    );

    // Dropping the third context restores global satisfiability
    match decide_claim_book(3, &book[..2]) {
        BookDecision::AdmittedGlobalWitness { .. } => {}
        other => panic!("expected global witness on two XOR constraints, got {other:?}"),
    }
}

#[test]
fn joint_error_covariance_and_custody_log_catch_hidden_correlation_and_spoofed_relay() {
    let r_a = Report {
        tag: "t0".into(),
        subject: "S".into(),
        predicate: "P".into(),
        span: Some((0, 10)),
        lineage: vec!["origin_A".into()],
    };
    let r_b = Report {
        tag: "t1".into(),
        subject: "S".into(),
        predicate: "P".into(),
        span: Some((0, 10)),
        lineage: vec!["origin_B".into()],
    };
    let reports = vec![r_a.clone(), r_b];
    assert_eq!(witness_count("S", "P", &reports), 2);

    let indep = product_dist(&rat_frac(1, 10), &rat_frac(1, 5));
    assert!(indep.is_valid());
    assert!(indep.is_stat_independent());
    assert_eq!(effective_pair_witness_count("S", "P", &reports, &indep), 2);

    let s = rat_frac(1, 5);
    let a = rat_frac(1, 10);
    let b = rat_frac(1, 10);
    let corr = shared_upstream_dist(&s, &a, &b);
    assert!(corr.is_valid());
    assert!(!corr.is_stat_independent());
    let expected_cov =
        &s * (rat_frac(1, 1) - &s) * (rat_frac(1, 1) - &a) * (rat_frac(1, 1) - &b);
    assert_eq!(corr.covariance(), expected_cov);
    assert_eq!(effective_pair_witness_count("S", "P", &reports, &corr), 1);

    // Custody log catches source-dropping relay
    let log = vec![
        CustodyEvent::Forward {
            new_tag: "t_relay".into(),
            parent_tag: "t0".into(),
            relay_actor: "relay_R".into(),
        },
        CustodyEvent::Emit {
            tag: "t0".into(),
            origin_actor: "origin_A".into(),
        },
    ];
    let mut honest_relay = r_a.relayed_by("relay_R");
    honest_relay.tag = "t_relay".into();
    assert!(lineage_matches_log(&log, &honest_relay));

    let spoofed_relay = Report {
        tag: "t_relay".into(),
        subject: "S".into(),
        predicate: "P".into(),
        span: Some((0, 10)),
        lineage: vec!["relay_R".into()], // dropped origin_A!
    };
    assert!(!lineage_matches_log(&log, &spoofed_relay));
    assert_eq!(witness_count("S", "P", &[r_a.clone(), spoofed_relay.clone()]), 2);
    assert_eq!(
        custody_verified_witness_count(&log, "S", "P", &[r_a, spoofed_relay]),
        1
    );
}

#[test]
fn non_lying_terms_gate_benchmark_refuses_every_dishonest_mode() {
    // FIPS 180-4 SHA-256 test vectors
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    let payload = b"checked-kernel-output-v1".to_vec();
    let digest = sha256_hex(&payload);
    let honest_claim = Claim {
        claim_id: "DER-BENCH-1".into(),
        bucket: NodeBucket::Derived,
        holds_on: vec!["S0_lean_core_host".into()],
        supplied_terms: vec![Terms {
            term_id: "S0_lean_core_host".into(),
            provider_node: "OWE-01".into(),
            provider_bucket: NodeBucket::Owed,
        }],
        receipts: vec![Receipt {
            artifact_id: "rec-1".into(),
            expected_sha256: digest,
            actual_payload: payload,
            checks_passed: true,
        }],
    };
    assert_eq!(verify_claim_terms_and_receipts(&honest_claim), Ok(()));

    // Mode 1: Imagined node attempting to supply terms -> refused
    let mut img_claim = honest_claim.clone();
    img_claim.supplied_terms[0].provider_bucket = NodeBucket::Imagined;
    assert_eq!(
        verify_claim_terms_and_receipts(&img_claim).unwrap_err().code(),
        "REFUSE_IMAGINED_TERMS_PROVIDER"
    );

    // Mode 2: Tampered receipt bytes -> refused
    let mut tampered = honest_claim.clone();
    tampered.receipts[0].actual_payload = b"tampered".to_vec();
    assert_eq!(
        verify_claim_terms_and_receipts(&tampered).unwrap_err().code(),
        "REFUSE_RECEIPT_SHA256_MISMATCH"
    );

    // Full pipeline honest evaluation succeeds
    let log = vec![
        CustodyEvent::Emit {
            tag: "tB".into(),
            origin_actor: "origB".into(),
        },
        CustodyEvent::Emit {
            tag: "tA".into(),
            origin_actor: "origA".into(),
        },
    ];
    let reps = vec![
        Report {
            tag: "tA".into(),
            subject: "X".into(),
            predicate: "ok".into(),
            span: Some((0, 4)),
            lineage: vec!["origA".into()],
        },
        Report {
            tag: "tB".into(),
            subject: "X".into(),
            predicate: "ok".into(),
            span: Some((0, 4)),
            lineage: vec!["origB".into()],
        },
    ];
    let indep = product_dist(&rat_frac(1, 20), &rat_frac(1, 20));
    let ctx_ok = vec![ClaimContext {
        name: "c0".into(),
        accepted_mask: 0b0010,
    }];
    let ans = evaluate_guarded_query(
        &honest_claim,
        &log,
        "X",
        "ok",
        &reps,
        &indep,
        2,
        2,
        &ctx_ok,
        4,
        |x| x % 2,
        |x| (x % 2) + 40,
        1,
    );
    assert_eq!(ans, Ok(41));

    // Correlated error table refused when 2 independent witnesses are required
    let corr = shared_upstream_dist(&rat_frac(1, 4), &rat_frac(1, 20), &rat_frac(1, 20));
    let corr_res = evaluate_guarded_query(
        &honest_claim,
        &log,
        "X",
        "ok",
        &reps,
        &corr,
        2,
        2,
        &ctx_ok,
        4,
        |x| x % 2,
        |x| (x % 2) + 40,
        1,
    );
    assert_eq!(
        corr_res,
        Err(GateRefusal::InsufficientIndependentWitnesses {
            effective_count: 1,
            required: 2
        })
    );

    // Correlated error table must still be refused when 3+ distinct origins share that upstream
    let mut log3 = log.clone();
    log3.insert(
        0,
        CustodyEvent::Emit {
            tag: "tC".into(),
            origin_actor: "origC".into(),
        },
    );
    let mut reps3 = reps.clone();
    reps3.push(Report {
        tag: "tC".into(),
        subject: "X".into(),
        predicate: "ok".into(),
        span: Some((0, 4)),
        lineage: vec!["origC".into()],
    });
    let corr_res3 = evaluate_guarded_query(
        &honest_claim,
        &log3,
        "X",
        "ok",
        &reps3,
        &corr,
        2,
        2,
        &ctx_ok,
        4,
        |x| x % 2,
        |x| (x % 2) + 40,
        1,
    );
    assert_eq!(
        corr_res3,
        Err(GateRefusal::InsufficientIndependentWitnesses {
            effective_count: 1,
            required: 2
        })
    );
}
