//! Finite checks for Stage 8 (`DER-14800`, `DER-14801`, `DER-14802`),
//! Rust module `omega_codex_kernels::spine::information::reasoning_gates_stage8`.
//!
//! Scope: exact integer replay of all four Stage 8 reasoning gates (Descent `DER-13002`,
//! Closure `DER-13004`, Holonomy `DER-13003` + `DER-14500`, and Record-Relative
//! Determination + Claim-Receipt + Custody `DER-160` / `DER-13000` / `DER-13001`),
//! all five adversarial attack classes (`0` false passes, `100` percent SHA-256 refusal
//! receipts), Woland cross-engine audit, exhaustive transcript-evaluator converse censuses
//! (`DER-14801`, retiring `OWE-18` via `DISCHARGED_BY`), exhaustive arity-one unary check
//! converse and binary counterexample censuses (`DER-14802`, retiring `OWE-22` via
//! `DISCHARGED_BY`), and checked arithmetic / domain boundary refusal receipts.

use omega_codex_kernels::spine::information::reasoning_gates_stage8::{
    actor_consistent_with_transcript, checked_sha256_hex, checked_walk_tally, ck_add_i128,
    ck_add_i64, ck_add_u32, ck_add_usize, ck_div_i64, ck_div_usize, ck_get, ck_get_copied,
    ck_get_mut, ck_i64_from_i128, ck_i64_from_usize, ck_mul_i128, ck_mul_i64, ck_mul_usize,
    ck_neg_i128, ck_neg_i64, ck_pow_usize, ck_rem_i64, ck_rem_usize, ck_sub_i128, ck_sub_i64,
    ck_sub_u32, ck_sub_usize, ck_u32_from_usize, ck_usize_from_i64, closure_eval_sharp_on_actor,
    compare_first_demand_indices, direct_same_t_sharp_on_actor, eval_closure_gate,
    eval_descent_gate, eval_determination_custody_gate, eval_holonomy_gate,
    eval_record_determination, restricted_below_n_closure_eval, reunion_scream_graph_stage8,
    run_adversarial_five_vector_audit, run_closure_two_report_census,
    run_descent_function_space_census, run_determination_192_census,
    run_fixed_report_readout_census, run_holonomy_triangle_and_parallel_census,
    run_n4_three_positive_links_census, run_transcript_converse_census, run_unary_converse_census,
    transcript_cls, transcript_cls_eval, transcript_closure_eval, verify_woland_cross_check,
    BoundCheckerReceipt, ClaimBucketStage8, ClaimEnvelopeStage8, CustodyHopStage8,
    DirectedTallyLink, DirectedWalkStep, FiniteRungRegime, GateKind, ObservationReportStage8,
    ProbeEntryStage8, ReasoningRefusalDetail, RungEventStage8, StakeLabelStage8,
    SuppliedTermStage8, MAX_GATE_RECORDS, MAX_HOLONOMY_LINKS, MAX_HOLONOMY_PLACES,
    MAX_PROBE_RANGE, MAX_REGIME_ARITY, MAX_REGIME_DATA, MAX_REPORT_FAMILY,
    MAX_WALK_STEPS_STAGE8,
};

#[test]
fn der14800_descent_and_closure_function_space_and_copy_protocol_censuses() {
    let holds = vec![String::from("S0_lean_core_host")];

    // Exhaustive (Fin 3 -> Fin 2) x (Fin 3 -> Fin 2): 64 pairs = 28 descending + 36 residue.
    let c3 = run_descent_function_space_census(3, 2, 2).expect("Fin 3 -> Fin 2 descent census");
    assert_eq!(c3.total_pairs, 64);
    assert_eq!(c3.descending_count, 28);
    assert_eq!(c3.residue_refused_count, 36);
    assert_eq!(c3.verified_receipt_count, 64);

    // Exhaustive (Fin 4 -> Fin 2) x (Fin 4 -> Fin 2): 256 pairs = 60 descending + 196 residue.
    let c4 = run_descent_function_space_census(4, 2, 2).expect("Fin 4 -> Fin 2 descent census");
    assert_eq!(c4.total_pairs, 256);
    assert_eq!(c4.descending_count, 60);
    assert_eq!(c4.residue_refused_count, 196);
    assert_eq!(c4.verified_receipt_count, 256);

    // Fixed reunion report [0, 1, 0] across Fin 3 -> Fin 2: 8 readouts = 4 descending + 4 residue.
    let reunion_rep = [0u32, 1u32, 0u32];
    assert_eq!(
        run_fixed_report_readout_census(&reunion_rep, 2).expect("fixed reunion census"),
        (8, 4, 4)
    );
    assert_eq!(
        run_fixed_report_readout_census(&[0u32, 0, 1, 1], 2).expect("fixed balanced Fin 4"),
        (16, 4, 12)
    );
    assert_eq!(
        run_fixed_report_readout_census(&[0u32, 0, 0, 1], 2).expect("fixed 3+1 Fin 4"),
        (16, 4, 12)
    );

    // DER-13002 reunion fixtures: separation [0, 1, 0] descends; people comparison [0, 0, 1] fails at (0, 2).
    let sep_cert = eval_descent_gate(
        "DER-13002-SEP",
        "omega_stage8_kernel",
        &holds,
        &reunion_rep,
        &[0i64, 1, 0],
    )
    .expect("reunion separation descends");
    assert_eq!(sep_cert.factor_table.get(&0), Some(&0));
    assert_eq!(sep_cert.factor_table.get(&1), Some(&1));
    assert_eq!(sep_cert.max_fibre_memory, 1);
    assert_eq!(sep_cert.certificate_sha256.len(), 64);

    let people_ref = eval_descent_gate(
        "DER-13002-PEOPLE",
        "omega_stage8_kernel",
        &holds,
        &reunion_rep,
        &[0i64, 0, 1],
    )
    .expect_err("reunion people must be refused");
    people_ref.verify_integrity().expect("valid refusal digest");
    assert_eq!(people_ref.refusal_code, "REFUSE_DESCENT_FIBRE_RESIDUE");
    assert_eq!(
        people_ref.detail,
        ReasoningRefusalDetail::DescentResiduePair {
            record_left: 0,
            record_right: 2,
            shared_report: 0,
            readout_left: 0,
            readout_right: 1,
        }
    );

    // DER-13004 3-state copy_protocol fixture: states [(0,1), (0,2), (1,2)], relative change [1, 2, 1].
    let r1 = vec![0u32, 0, 1];
    let r2 = vec![1u32, 2, 2];
    let rel_change = [1i64, 2, 1];

    let r1_ref = eval_closure_gate(
        "DER-13004-COPY-R1",
        "omega_stage8_kernel",
        &holds,
        std::slice::from_ref(&r1),
        &rel_change,
    )
    .expect_err("r1 alone must leave residue on (0,1) vs (0,2)");
    r1_ref.verify_integrity().expect("r1 refusal integrity");
    assert_eq!(
        r1_ref.detail,
        ReasoningRefusalDetail::ClosureResiduePair {
            record_left: 0,
            record_right: 1,
            joint_reports: vec![0],
            readout_left: 1,
            readout_right: 2,
        }
    );

    let r2_ref = eval_closure_gate(
        "DER-13004-COPY-R2",
        "omega_stage8_kernel",
        &holds,
        std::slice::from_ref(&r2),
        &rel_change,
    )
    .expect_err("r2 alone must leave residue on (0,2) vs (1,2)");
    r2_ref.verify_integrity().expect("r2 refusal integrity");
    assert_eq!(
        r2_ref.detail,
        ReasoningRefusalDetail::ClosureResiduePair {
            record_left: 1,
            record_right: 2,
            joint_reports: vec![2],
            readout_left: 2,
            readout_right: 1,
        }
    );

    let joint_cert = eval_closure_gate(
        "DER-13004-COPY-JOINT",
        "omega_stage8_kernel",
        &holds,
        &[r1, r2],
        &rel_change,
    )
    .expect("joint [r1, r2] closes copy_protocol");
    assert_eq!(joint_cert.joint_factor_table.len(), 3);
    assert_eq!(joint_cert.joint_factor_table.get(&vec![0u32, 1]), Some(&1));
    assert_eq!(joint_cert.joint_factor_table.get(&vec![0u32, 2]), Some(&2));
    assert_eq!(joint_cert.joint_factor_table.get(&vec![1u32, 2]), Some(&1));

    // Exhaustive 2-report census on Fin 3 -> Fin 2: 64 families for a3 = [0,1,0] (36 closing,
    // 8 strictly cooperative, 28 residue) and 512 total binary triples.
    let clos = run_closure_two_report_census().expect("2-report closure census");
    assert_eq!(clos.total_two_report_families_for_a3, 64);
    assert_eq!(clos.closing_for_a3, 36);
    assert_eq!(clos.strictly_cooperative_for_a3, 8);
    assert_eq!(clos.residue_for_a3, 28);
    assert_eq!(clos.total_512_triples, 512);
    assert_eq!(clos.triples_closing, 344);
    assert_eq!(clos.triples_residue, 168);
}

#[test]
fn der14800_holonomy_reunion_scream_38_and_triangle_parallel_censuses() {
    let holds = vec![String::from("S0_lean_core_host")];
    let reunion = reunion_scream_graph_stage8();

    // Direct walk (link 2) vs two-step walk (links 0, 1): 40 - 2 = 38 closed scream walk.
    let scream_walk = [
        DirectedWalkStep {
            link_index: 2,
            forward: true,
        },
        DirectedWalkStep {
            link_index: 1,
            forward: false,
        },
        DirectedWalkStep {
            link_index: 0,
            forward: false,
        },
    ];
    assert_eq!(
        checked_walk_tally(3, &reunion, 0, &scream_walk),
        Ok((0, 38))
    );

    let hol_ref = eval_holonomy_gate(
        "DER-13003-REUNION",
        "omega_stage8_kernel",
        &holds,
        3,
        &reunion,
        Some((0, &scream_walk)),
    )
    .expect_err("reunion scream walk must be refused");
    hol_ref.verify_integrity().expect("scream refusal integrity");
    assert_eq!(hol_ref.refusal_code, "REFUSE_HOLONOMY_NONZERO_WALK");
    assert_eq!(
        hol_ref.detail,
        ReasoningRefusalDetail::HolonomyNonzeroWalk {
            root: 0,
            walk: scream_walk.to_vec(),
            tally: 38,
        }
    );

    // Spanning-forest cycle check without a supplied walk also catches the nonzero cycle.
    let forest_ref = eval_holonomy_gate(
        "DER-13003-REUNION-FOREST",
        "omega_stage8_kernel",
        &holds,
        3,
        &reunion,
        None,
    )
    .expect_err("spanning-forest cycle check must catch reunion scream");
    forest_ref.verify_integrity().expect("forest refusal integrity");
    match forest_ref.detail {
        ReasoningRefusalDetail::HolonomyNonzeroWalk { root, walk, tally } => {
            assert_eq!(root, 0);
            assert_eq!(tally.abs(), 38);
            assert_eq!(checked_walk_tally(3, &reunion, root, &walk), Ok((root, tally)));
        }
        other => panic!("expected HolonomyNonzeroWalk, got {other:?}"),
    }

    // 2-place scream closed walk (+40 forward on 0->1, -2 forward on 1->0 => +38) vs balanced (+40, -40).
    let two_place_scream = [
        DirectedTallyLink {
            src: 0,
            dst: 1,
            tally: 40,
        },
        DirectedTallyLink {
            src: 1,
            dst: 0,
            tally: -2,
        },
    ];
    let loop_010 = [
        DirectedWalkStep {
            link_index: 0,
            forward: true,
        },
        DirectedWalkStep {
            link_index: 1,
            forward: true,
        },
    ];
    let two_ref = eval_holonomy_gate(
        "DER-13003-LOOP38",
        "omega_stage8_kernel",
        &holds,
        2,
        &two_place_scream,
        Some((0, &loop_010)),
    )
    .expect_err("40 + (-2) = 38 must be refused");
    two_ref.verify_integrity().expect("loop38 refusal integrity");
    assert_eq!(
        two_ref.detail,
        ReasoningRefusalDetail::HolonomyNonzeroWalk {
            root: 0,
            walk: loop_010.to_vec(),
            tally: 38,
        }
    );

    let two_place_balanced = [
        DirectedTallyLink {
            src: 0,
            dst: 1,
            tally: 40,
        },
        DirectedTallyLink {
            src: 1,
            dst: 0,
            tally: -40,
        },
    ];
    let bal_cert = eval_holonomy_gate(
        "DER-13003-BALANCED",
        "omega_stage8_kernel",
        &holds,
        2,
        &two_place_balanced,
        Some((0, &loop_010)),
    )
    .expect("balanced +40 / -40 is exact");
    assert_eq!(bal_cert.potential, vec![0, 40]);
    assert_eq!(bal_cert.component_count, 1);
    assert_eq!(bal_cert.cycle_rank, 1);
    assert_eq!(bal_cert.query_walk_tally, 0);

    // DER-13003 weight census in [-2, 2]: 19/125 triangle exact, 5/25 parallel exact.
    assert_eq!(
        run_holonomy_triangle_and_parallel_census().expect("triangle & parallel census"),
        (125, 19, 106, 25, 5, 20)
    );
}

#[test]
fn der14800_determination_192_census_five_adversaries_and_woland_audit() {
    // NIST FIPS 180-4 SHA-256 vectors.
    assert_eq!(
        checked_sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        checked_sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    let holds = vec![String::from("S0_lean_core_host")];

    // DER-160 negative fixtures on Bool = [false, true]:
    // truth_without_determination: constRec = [0, 0], isTrue = [false, true] at state 1 (true).
    let twd_ref = eval_record_determination(
        "DER-160-TWD",
        "omega_stage8_kernel",
        &holds,
        &[0u32, 0],
        &[false, true],
        1,
    )
    .expect_err("truth without determination must fail with fiber witness 0");
    twd_ref.verify_integrity().expect("twd refusal integrity");
    assert_eq!(
        twd_ref.detail,
        ReasoningRefusalDetail::DeterminationFiberCounterwitness {
            target_state: 1,
            witness_state: 0,
            shared_record: 0,
        }
    );

    // finer_determines_more: idRec = [0, 1] determines isTrue at state 1.
    assert_eq!(
        eval_record_determination(
            "DER-160-FINER",
            "omega_stage8_kernel",
            &holds,
            &[0u32, 1],
            &[false, true],
            1,
        ),
        Ok((1, true, true))
    );

    // Exhaustive 192-state determination census on Fin 3 -> Fin 2.
    let det_census = run_determination_192_census().expect("192 determination census");
    assert_eq!(det_census.total_evaluations, 192);
    assert_eq!(
        det_census.determined_count + det_census.refused_count,
        192
    );
    assert_eq!(det_census.factive_matches, det_census.determined_count);
    assert_eq!(
        det_census.positive_introspection_matches,
        det_census.determined_count
    );
    assert_eq!(
        det_census.negative_introspection_matches,
        det_census.refused_count
    );

    // All 5 adversarial attack vectors: 0 false passes, 10/10 verified refusal receipts.
    let adv = run_adversarial_five_vector_audit().expect("5-vector adversarial audit");
    assert_eq!(adv.total_adversarial_cases, 10);
    assert_eq!(adv.false_passes, 0);
    assert_eq!(adv.verified_refusal_receipts, 10);
    assert_eq!(adv.per_vector_refusals, [2, 2, 2, 2, 2]);

    // Direct Gate 4 invocation: accepted honest envelope + Woland cross-check, and empty holds_on refusal.
    let rec_sha = checked_sha256_hex(b"direct-gate4-record");
    let mut env = ClaimEnvelopeStage8 {
        claim_id: String::from("DER-14800-DIRECT"),
        bucket: ClaimBucketStage8::Derived,
        statement_text: String::from("state_1_determined_with_two_origins"),
        holds_on: holds.clone(),
        supplied_terms: vec![SuppliedTermStage8 {
            term_id: String::from("S0_lean_core_host"),
            provider_node: String::from("OWE-01"),
            provider_bucket: ClaimBucketStage8::Owed,
        }],
        target_record_sha256: rec_sha.clone(),
        target_scope_tag: String::from("R4_SCOPE"),
        receipt: None,
    };
    let claim_sha = env.compute_claim_sha256();
    env.receipt = Some(BoundCheckerReceipt {
        artifact_id: String::from("rec-direct"),
        bound_claim_id: String::from("DER-14800-DIRECT"),
        bound_claim_sha256: claim_sha,
        bound_record_sha256: rec_sha,
        bound_scope_tag: String::from("R4_SCOPE"),
        checker_id: String::from("omega_stage8_kernel"),
        checks_passed: true,
    });
    let log = [
        CustodyHopStage8::Emit {
            tag: 1,
            origin_actor: 101,
        },
        CustodyHopStage8::Emit {
            tag: 2,
            origin_actor: 202,
        },
    ];
    let obs = [
        ObservationReportStage8 {
            tag: 1,
            subject: 5,
            predicate: 9,
            span: Some((0, 4)),
            lineage: vec![101],
        },
        ObservationReportStage8 {
            tag: 2,
            subject: 5,
            predicate: 9,
            span: Some((4, 8)),
            lineage: vec![202],
        },
    ];
    let direct_cert = eval_determination_custody_gate(
        &env,
        "omega_stage8_kernel",
        &[0u32, 1, 1],
        &[false, true, true],
        1,
        5,
        9,
        &obs,
        &log,
        2,
    )
    .expect("honest Gate 4 envelope accepted");
    assert_eq!(direct_cert.distinct_origin_witnesses, 2);
    assert!(direct_cert.factive_at_target);
    assert!(direct_cert.positive_introspection_on_fiber);

    // Woland cross-engine check: shared checker ID and tampered digest both refused.
    let mut dummy_cert = direct_cert;
    assert!(verify_woland_cross_check(&dummy_cert, "woland_independent_auditor").is_ok());

    let same_checker_err = verify_woland_cross_check(&dummy_cert, "omega_stage8_kernel")
        .expect_err("shared checker ID must be refused");
    same_checker_err.verify_integrity().expect("valid refusal");
    assert_eq!(same_checker_err.refusal_code, "REFUSE_SHARED_CHECKER_ID");

    dummy_cert.certificate_sha256 = checked_sha256_hex(b"tampered");
    let tampered_err = verify_woland_cross_check(&dummy_cert, "woland_independent_auditor")
        .expect_err("tampered certificate digest must be refused");
    tampered_err.verify_integrity().expect("valid refusal");
    assert_eq!(tampered_err.refusal_code, "REFUSE_RECEIPT_DIGEST_TAMPERED");
}

#[test]
fn der14801_transcript_evaluator_converse_owe18_censuses_and_bridges() {
    // Exhaustive censuses for n = 1, 2, 3, 4: 100% bidirectional equivalence Fixes <-> closureEval sharp.
    let c1 = run_transcript_converse_census(1).expect("n=1 transcript census");
    assert_eq!(c1.total_partial_transcripts, 1);
    assert_eq!(c1.iff_matches, 1);

    let c2 = run_transcript_converse_census(2).expect("n=2 transcript census");
    assert_eq!(c2.total_partial_transcripts, 3);
    assert_eq!(c2.satisfiable_transcripts, 3);
    assert_eq!(c2.fixes_count, 2);
    assert_eq!(c2.closure_acquires_count, 2);
    assert_eq!(c2.iff_matches, 3);

    // Exact n = 3 (27-transcript) census split matching swarm3 & Lean:
    let c3 = run_transcript_converse_census(3).expect("n=3 transcript census");
    assert_eq!(c3.pair_count, 3);
    assert_eq!(c3.partition_count, 5);
    assert_eq!(c3.total_partial_transcripts, 27);
    assert_eq!(c3.satisfiable_transcripts, 24);
    assert_eq!(c3.inconsistent_transcripts, 3);
    assert_eq!(c3.fixes_count, 17);
    assert_eq!(c3.satisfiable_fixes_count, 14);
    assert_eq!(c3.closure_acquires_count, 17);
    assert_eq!(c3.direct_same_t_acquires_count, 14);
    assert_eq!(c3.transitive_gap_count, 3);
    assert_eq!(c3.raw_same_t_nontransitive_count, 6);
    assert_eq!(c3.cls_consistent_on_all_satisfiable, 24);
    assert_eq!(c3.iff_matches, 27);

    // Exact n = 4 (729-transcript) census + C(6, 3) = 20 (16 spanning trees + 4 triangles),
    // matching TranscriptEvaluatorConverse.lean `partialTranscriptCensus4 = (729, 470, 259, 250, 250, 129)`.
    let c4 = run_transcript_converse_census(4).expect("n=4 transcript census");
    assert_eq!(c4.pair_count, 6);
    assert_eq!(c4.partition_count, 15);
    assert_eq!(c4.total_partial_transcripts, 729);
    assert_eq!(c4.satisfiable_transcripts, 470);
    assert_eq!(c4.inconsistent_transcripts, 259);
    assert_eq!(c4.satisfiable_fixes_count, 250);
    assert_eq!(c4.fixes_count, 509);
    assert_eq!(c4.closure_acquires_count, 509);
    assert_eq!(c4.direct_same_t_acquires_count, 388);
    assert_eq!(c4.transitive_gap_count, 121);
    assert_eq!(c4.cls_consistent_on_all_satisfiable, 470);
    assert_eq!(c4.iff_matches, 729);
    assert_eq!(
        run_n4_three_positive_links_census().expect("n=4 3-link positive census"),
        (20, 16, 4)
    );

    // T_chain = [(0, 1, true), (1, 2, true)] at n = 3: closureEval sharp, sameT fails at (0, 2).
    let t_chain = [
        ProbeEntryStage8 {
            left: 0,
            right: 1,
            answered_same: true,
        },
        ProbeEntryStage8 {
            left: 1,
            right: 2,
            answered_same: true,
        },
    ];
    let one_class = [0usize, 0, 0];
    assert_eq!(actor_consistent_with_transcript(&t_chain, &one_class), Ok(true));
    assert_eq!(closure_eval_sharp_on_actor(3, &t_chain, &one_class), Ok(true));
    assert_eq!(direct_same_t_sharp_on_actor(3, &t_chain, &one_class), Ok(false));
    assert_eq!(transcript_cls(&t_chain, 0), transcript_cls(&t_chain, 2));

    // T_bridge = [(0, 2, true), (1, 2, true)] at n = 2: unrestricted closureEval routes through 2 >= n,
    // whereas range-restricted (< n) closure fails on (0, 1).
    let t_bridge = [
        ProbeEntryStage8 {
            left: 0,
            right: 2,
            answered_same: true,
        },
        ProbeEntryStage8 {
            left: 1,
            right: 2,
            answered_same: true,
        },
    ];
    assert_eq!(transcript_closure_eval(&t_bridge, 0, 1), Ok(true));
    assert!(transcript_cls_eval(&t_bridge, 0, 1));
    assert!(!restricted_below_n_closure_eval(2, &t_bridge, 0, 1));

    // two_false_probes_do_not_fix: [(0, 1, false), (1, 2, false)] on n = 3 admits both [0, 1, 2]
    // and [0, 1, 0], so closureEval is sharp on [0, 1, 2] and not sharp on [0, 1, 0].
    let t_two_false = [
        ProbeEntryStage8 {
            left: 0,
            right: 1,
            answered_same: false,
        },
        ProbeEntryStage8 {
            left: 1,
            right: 2,
            answered_same: false,
        },
    ];
    assert_eq!(actor_consistent_with_transcript(&t_two_false, &[0, 1, 2]), Ok(true));
    assert_eq!(actor_consistent_with_transcript(&t_two_false, &[0, 1, 0]), Ok(true));
    assert_eq!(closure_eval_sharp_on_actor(3, &t_two_false, &[0, 1, 2]), Ok(true));
    assert_eq!(closure_eval_sharp_on_actor(3, &t_two_false, &[0, 1, 0]), Ok(false));
}

#[test]
fn der14802_unary_check_converse_owe22_censuses_and_first_demand_alignment() {
    let uc = run_unary_converse_census().expect("unary check converse census");
    // 16 (forms=[1]) + 256 (forms=[1,1]) = 272 regimes * 9 pairs = 2,448 pairs, 100% agreement.
    assert_eq!(uc.unary_regimes_checked, 272);
    assert_eq!(uc.unary_pairs_checked, 2_448);
    assert_eq!(uc.unary_separable_iff_matches, 2_448);
    assert_eq!(uc.unary_collapsed_iff_matches, 2_448);
    assert_eq!(uc.unary_demand_matches, 272);

    // Binary counterexamples: 14 / 32 on data = 2, and 1,488 unordered / 2,976 ordered on data = 3 (512 tables).
    assert_eq!(uc.binary_regimes_checked, 32);
    assert_eq!(uc.binary_separable_but_unary_false_count, 14);
    assert_eq!(uc.binary_data3_tables_checked, 512);
    assert_eq!(uc.binary_data3_unordered_discrepancies, 1_488);
    assert_eq!(uc.binary_data3_ordered_discrepancies, 2_976);
    assert!(uc.malformed_unary_true_but_not_separable_verified);

    // Exact data = 2 unary censuses matching UnaryCheckConverse.lean:
    // 1-unary-form (8 regimes: 2 separable, 6 collapsed, 0 mismatches),
    // 2-unary-forms (64 regimes: 28 separable, 36 collapsed, 0 mismatches).
    let mut u1_sep = 0usize;
    let mut u1_mis = 0usize;
    for im in 0..4usize {
        let mut insts = Vec::new();
        if (im & 1) != 0 {
            insts.push((0usize, vec![0usize]));
        }
        if (im & 2) != 0 {
            insts.push((0usize, vec![1usize]));
        }
        for rm in 0..2usize {
            let r = FiniteRungRegime {
                data: 2,
                forms: vec![1],
                insts: insts.clone(),
                rules: if rm == 1 { vec![0] } else { Vec::new() },
                reqs: Vec::new(),
            };
            let u = r.unary_separated_bool(0, 1);
            let s = r.context_separable(0, 1).expect("u1 sep");
            if s {
                u1_sep += 1;
            }
            if u != s {
                u1_mis += 1;
            }
        }
    }
    assert_eq!((u1_sep, u1_mis), (2, 0));

    let mut u2_sep = 0usize;
    let mut u2_col = 0usize;
    let mut u2_mis = 0usize;
    let all_u2 = [(0usize, 0usize), (0, 1), (1, 0), (1, 1)];
    for im in 0..16usize {
        let mut insts = Vec::new();
        for (bit, &(f, d)) in all_u2.iter().enumerate() {
            if ((im >> bit) & 1) != 0 {
                insts.push((f, vec![d]));
            }
        }
        for rm in 0..4usize {
            let mut rules = Vec::new();
            if (rm & 1) != 0 {
                rules.push(0);
            }
            if (rm & 2) != 0 {
                rules.push(1);
            }
            let r = FiniteRungRegime {
                data: 2,
                forms: vec![1, 1],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            let u = r.unary_separated_bool(0, 1);
            let s = r.context_separable(0, 1).expect("u2 sep");
            if s {
                u2_sep += 1;
            } else {
                u2_col += 1;
            }
            if u != s {
                u2_mis += 1;
            }
        }
    }
    assert_eq!((u2_sep, u2_col, u2_mis), (28, 36, 0));

    // First-demand index alignment on arity-1 RungEvent histories under symmetric stakes.
    let genesis = FiniteRungRegime::genesis();
    let all_apart = |i: usize, j: usize| {
        if i == j {
            StakeLabelStage8::Free
        } else {
            StakeLabelStage8::Apart
        }
    };
    let h2 = [RungEventStage8::AdmitDatum, RungEventStage8::AdmitDatum];
    let h3 = [
        RungEventStage8::Supply(0),
        RungEventStage8::AdmitDatum,
        RungEventStage8::AdmitDatum,
    ];
    let h_resolve = [
        RungEventStage8::AdmitDatum,
        RungEventStage8::AdmitDatum,
        RungEventStage8::AdmitForm(1),
        RungEventStage8::AdmitInst(0, vec![0]),
    ];
    assert_eq!(
        compare_first_demand_indices(&genesis, &h2, &all_apart),
        Ok((Some(2), Some(2)))
    );
    assert_eq!(
        compare_first_demand_indices(&genesis, &h3, &all_apart),
        Ok((Some(3), Some(3)))
    );
    assert_eq!(
        compare_first_demand_indices(&genesis, &h_resolve, &all_apart),
        Ok((Some(2), Some(2)))
    );
    let resolved = FiniteRungRegime::replay(&genesis, &h_resolve)
        .expect("replay ok")
        .expect("accepted");
    assert!(!resolved.has_demand_bool(&all_apart));
    assert_eq!(resolved.context_has_demand(&all_apart), Ok(false));

    // Off-diagonal asymmetric stake check: S(0, 1) = Free, S(1, 0) = Apart separates i != j from i < j.
    let asym_stake = |i: usize, j: usize| {
        if i == 1 && j == 0 {
            StakeLabelStage8::Apart
        } else {
            StakeLabelStage8::Free
        }
    };
    let empty_two = FiniteRungRegime {
        data: 2,
        forms: vec![1],
        insts: Vec::new(),
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    assert!(empty_two.has_demand_bool(&asym_stake));
    assert_eq!(empty_two.context_has_demand(&asym_stake), Ok(false));
}

#[test]
fn checked_arithmetic_and_domain_refusal_receipts_never_wrap_or_panic() {
    let refusals = [
        ck_add_usize(usize::MAX, 1, "u_add").unwrap_err(),
        ck_sub_usize(0, 1, "u_sub").unwrap_err(),
        ck_mul_usize(usize::MAX, 2, "u_mul").unwrap_err(),
        ck_div_usize(7, 0, "u_div").unwrap_err(),
        ck_rem_usize(7, 0, "u_rem").unwrap_err(),
        ck_pow_usize(10, 40, "u_pow").unwrap_err(),
        ck_add_u32(u32::MAX, 1, "u32_add").unwrap_err(),
        ck_sub_u32(0, 1, "u32_sub").unwrap_err(),
        ck_add_i64(i64::MAX, 1, "i64_add").unwrap_err(),
        ck_sub_i64(i64::MIN, 1, "i64_sub").unwrap_err(),
        ck_mul_i64(i64::MAX, 2, "i64_mul").unwrap_err(),
        ck_div_i64(i64::MIN, -1, "i64_div").unwrap_err(),
        ck_rem_i64(i64::MIN, -1, "i64_rem").unwrap_err(),
        ck_neg_i64(i64::MIN, "i64_neg").unwrap_err(),
        ck_add_i128(i128::MAX, 1, "i128_add").unwrap_err(),
        ck_sub_i128(i128::MIN, 1, "i128_sub").unwrap_err(),
        ck_mul_i128(i128::MAX, 2, "i128_mul").unwrap_err(),
        ck_neg_i128(i128::MIN, "i128_neg").unwrap_err(),
        ck_u32_from_usize(usize::MAX, "u32_conv").unwrap_err(),
        ck_usize_from_i64(-1, "usize_i64").unwrap_err(),
        ck_i64_from_usize(usize::MAX, "i64_usize").unwrap_err(),
        ck_i64_from_i128(i128::MAX, "i64_i128").unwrap_err(),
        ck_get(&[10u32, 20], 2, "oob_get").unwrap_err(),
        ck_get_copied(&[10u32, 20], 5, "oob_copy").unwrap_err(),
        ck_get_mut(&mut [10u32, 20], 3, "oob_mut").unwrap_err(),
    ];
    for r in &refusals {
        r.verify_integrity().expect("overflow/domain refusal receipt integrity");
        assert_eq!(r.receipt_sha256.len(), 64);
    }

    // Domain bound & shape mismatch refusal receipts across the Stage 8 gates.
    let holds = vec![String::from("S0_lean_core_host")];
    let shape_err = eval_descent_gate("C", "chk", &holds, &[0u32, 1], &[1i64])
        .expect_err("descent shape mismatch");
    shape_err.verify_integrity().expect("shape refusal integrity");
    assert_eq!(shape_err.gate_kind, GateKind::Descent);
    assert_eq!(shape_err.refusal_code, "REFUSE_SHAPE_MISMATCH");

    assert!(MAX_GATE_RECORDS >= 4_096);
    assert!(MAX_REPORT_FAMILY >= 64);
    assert!(MAX_HOLONOMY_PLACES >= 1_024);
    assert!(MAX_HOLONOMY_LINKS >= 4_096);
    assert!(MAX_WALK_STEPS_STAGE8 >= 8_192);
    assert!(MAX_PROBE_RANGE >= 6);
    assert!(MAX_REGIME_DATA >= 6);
    assert!(MAX_REGIME_ARITY >= 4);
}
