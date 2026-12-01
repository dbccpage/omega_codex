use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use omega_codex_kernels::spine::information::learning_swarm_stage9::{
    all_wf_contexts, at_most_n_bound, audit_with_woland, build_signed_receipt, canon_reps,
    canonical_stage9_32_manifest_and_outcomes, canonical_stage9_claim_book, capped_eval_matrix,
    capped_probe_next_query, ck_add_u64, ck_add_usize, ck_div_u64, ck_div_usize, ck_mul_usize,
    ck_pow_usize, ck_shl_u64, ck_sub_usize, class_count, classify_and_route_prompt,
    closure_eval_insufficiency_witnesses, count_distinct_classes, elevate_claim,
    evaluate_swarm_batch, first_demand_index_general_opt, has_demand_general_bool, is_sharp_on_actor,
    minimax_probe_depth, ordered_has_demand_unary_bool, run_capped_probe_proto,
    run_capped_proto_18_cell_census, run_gen_binary_data3_census, run_mixed_arity_data2_census,
    run_rep_list_invariance_census, run_unary_272_parity_census, separable_general_bool,
    unary_separated_bool, validate_claim_ledger, verify_adaptive_lower_bound_on_proto,
    verify_held_out_partition, AbstentionKindStage9, ClaimBookNodeStage9, LearningRefusalKind,
    ObligationOutcomeKindStage9, ProbeEntryStage9, RungEventStage9, RungRegimeStage9,
    StakeLabelStage9, SwarmClaimRecordStage9, SwarmClaimStatusStage9, ADAPTIVE_16_IDS_SHA256,
    HELDOUT_16_IDS_SHA256, LEARNING_SWARM_FAMILY_SHA256, LEARNING_SWARM_MANIFEST_DOC_SHA256,
    MANIFEST_32_IDS_SHA256,
};
use omega_codex_kernels::spine::information::reasoning_gates_stage8::checked_sha256_hex;

fn worktree_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("crate sits at <worktree>/code/rust/src/checks/checks_g07")
        .to_path_buf()
}

#[test]
fn der14850_capped_probe_18_cell_census_minimax_and_adversaries() {
    assert_eq!(at_most_n_bound(1, 1).unwrap(), 0);
    assert_eq!(at_most_n_bound(1, 6).unwrap(), 0);
    assert_eq!(at_most_n_bound(2, 3).unwrap(), 2);
    assert_eq!(at_most_n_bound(3, 6).unwrap(), 9);
    assert_eq!(at_most_n_bound(4, 6).unwrap(), 12);
    assert_eq!(
        at_most_n_bound(0, 3).unwrap_err().kind,
        LearningRefusalKind::DomainViolation
    );
    assert_eq!(
        at_most_n_bound(4, 3).unwrap_err().kind,
        LearningRefusalKind::DomainViolation
    );

    let census = run_capped_proto_18_cell_census().expect("18-cell census runs cleanly");
    let expected: [(usize, usize, usize, usize, usize, bool); 18] = [
        (1, 1, 1, 0, 0, true),
        (1, 2, 1, 0, 0, true),
        (1, 3, 1, 0, 0, true),
        (1, 4, 1, 0, 0, true),
        (1, 5, 1, 0, 0, true),
        (1, 6, 1, 0, 0, true),
        (2, 2, 2, 1, 1, true),
        (2, 3, 4, 2, 2, true),
        (2, 4, 8, 3, 3, true),
        (2, 5, 16, 4, 4, true),
        (2, 6, 32, 5, 5, true),
        (3, 3, 5, 3, 3, true),
        (3, 4, 14, 5, 5, true),
        (3, 5, 41, 7, 7, true),
        (3, 6, 122, 9, 9, true),
        (4, 4, 15, 6, 6, true),
        (4, 5, 51, 9, 9, true),
        (4, 6, 187, 12, 12, true),
    ];
    assert_eq!(census.len(), expected.len());
    let mut total_partitions = 0usize;
    for (row, &(bn, n, cnt, max_p, bnd, sharp)) in census.iter().zip(expected.iter()) {
        assert_eq!(row.big_n, bn);
        assert_eq!(row.n, n);
        assert_eq!(row.partition_count, cnt);
        assert_eq!(row.max_probes, max_p);
        assert_eq!(row.at_most_n_bound, bnd);
        assert_eq!(row.all_sharp, sharp);
        total_partitions += row.partition_count;
    }
    assert_eq!(total_partitions, 503);

    // Promise-blind closureEval insufficiency vs promise-aware cappedEval
    let ((_, blind_n1, aware_n1), (_, blind_n2, aware_n2)) =
        closure_eval_insufficiency_witnesses().expect("insufficiency witnesses evaluate");
    assert!(!blind_n1 && aware_n1);
    assert!(!blind_n2 && aware_n2);

    // Non-member fails under promise-aware protocol (corresponds to M01)
    let non_member = vec![0usize, 1, 2];
    let tr_bad = run_capped_probe_proto(2, 3, &non_member).expect("proto runs on fixed budget");
    let eval_bad = capped_eval_matrix(2, 3, &tr_bad).expect("capped eval computes");
    assert!(!is_sharp_on_actor(&eval_bad, &non_member).expect("sharpness compares"));

    // Adaptive adversary lower bounds across all N = 2..=4, n = N..=6 at budget = bound - 1
    for big_n in 2..=4usize {
        for n in big_n..=6usize {
            let bound = at_most_n_bound(big_n, n).unwrap();
            let defeat_capped = verify_adaptive_lower_bound_on_proto(
                big_n,
                n,
                bound - 1,
                |tr: &[ProbeEntryStage9]| {
                    Ok(capped_probe_next_query(big_n, n, tr)?.unwrap_or((0, 0)))
                },
            )
            .expect("capped prefix defeated under bound");
            assert_eq!(defeat_capped.trace.len(), bound - 1);
            assert!(count_distinct_classes(&defeat_capped.actor_one) <= big_n);
            assert!(count_distinct_classes(&defeat_capped.actor_two) <= big_n);
            if big_n < n {
                assert!(defeat_capped.exact_classes_witnessed);
                assert_eq!(count_distinct_classes(&defeat_capped.actor_one), big_n);
                assert_eq!(count_distinct_classes(&defeat_capped.actor_two), big_n);
            }
            let (sa, sb) = defeat_capped.split_pair;
            assert_ne!(
                defeat_capped.actor_one[sa] == defeat_capped.actor_one[sb],
                defeat_capped.actor_two[sa] == defeat_capped.actor_two[sb]
            );

            // Second distinct protocol: sequential pairwise scanner over distinct pairs
            let mut pairs = Vec::new();
            for i in 0..n {
                for j in (i + 1)..n {
                    pairs.push((i, j));
                }
            }
            let defeat_seq = verify_adaptive_lower_bound_on_proto(
                big_n,
                n,
                bound - 1,
                |tr: &[ProbeEntryStage9]| Ok(pairs[tr.len()]),
            )
            .expect("sequential protocol defeated under bound");
            assert_eq!(defeat_seq.trace.len(), bound - 1);
        }
    }

    // Exact minimax confirmation for n <= 4 including diagonal 0-probe contrast
    for n in 1..=4usize {
        for big_n in 1..=n {
            let mm_at_most = minimax_probe_depth(big_n, n, false).unwrap();
            let bnd = at_most_n_bound(big_n, n).unwrap();
            assert_eq!(mm_at_most, bnd);
            let mm_exact = minimax_probe_depth(big_n, n, true).unwrap();
            if big_n == n {
                assert_eq!(mm_exact, 0);
            } else {
                assert_eq!(mm_exact, bnd);
            }
        }
    }
}

#[test]
fn der14851_general_demand_decidability_and_rep_list_invariance() {
    let bin_data3 = run_gen_binary_data3_census().expect("genBinaryData3 census");
    assert_eq!(bin_data3.total_regimes, 512);
    assert_eq!(bin_data3.collapsed_pair_01, 16);
    assert_eq!(bin_data3.separated_pair_01, 496);

    let mixed = run_mixed_arity_data2_census().expect("mixedArityData2 census");
    assert_eq!(mixed.total_regimes, 256);
    assert_eq!(mixed.holds_two_count, 148);
    assert_eq!(mixed.apart_demand_count, 108);
    assert_eq!(mixed.same_demand_count, 148);
    assert_eq!(mixed.unary_divergences, 84);

    let unary_parity_count = run_unary_272_parity_census().expect("272 arity-1 parity checks");
    assert_eq!(unary_parity_count, 272);

    // Binary form counterexample: separates generally on (0,1), invisible to unary probe
    let binary_form = RungRegimeStage9 {
        data: 2,
        forms: vec![2],
        insts: vec![(0, vec![0, 1])],
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    let all_apart = |_: usize, _: usize| StakeLabelStage9::Apart;
    let all_same = |_: usize, _: usize| StakeLabelStage9::Same;
    assert_eq!(all_wf_contexts(&binary_form).unwrap().len(), 5);
    assert!(separable_general_bool(&binary_form, 0, 1).unwrap());
    assert!(!unary_separated_bool(&binary_form, 0, 1));
    assert!(!has_demand_general_bool(&all_apart, &binary_form).unwrap());
    assert!(ordered_has_demand_unary_bool(&all_apart, &binary_form).unwrap());
    assert!(has_demand_general_bool(&all_same, &binary_form).unwrap());
    assert!(!ordered_has_demand_unary_bool(&all_same, &binary_form).unwrap());

    // First-demand index differs on stuttered supply history despite reaching identical regime
    let genesis = RungRegimeStage9 {
        data: 0,
        forms: Vec::new(),
        insts: Vec::new(),
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    let h2 = vec![RungEventStage9::AdmitDatum, RungEventStage9::AdmitDatum];
    let h3 = vec![
        RungEventStage9::Supply(0),
        RungEventStage9::AdmitDatum,
        RungEventStage9::AdmitDatum,
    ];
    assert_eq!(
        first_demand_index_general_opt(&all_apart, &genesis, &h2).unwrap(),
        Some(2)
    );
    assert_eq!(
        first_demand_index_general_opt(&all_apart, &genesis, &h3).unwrap(),
        Some(3)
    );

    // Representative-list length invariance census (OWE-27)
    let rep_inv = run_rep_list_invariance_census().expect("rep list invariance census");
    assert_eq!(rep_inv.rep_pair_class_count, 2);
    assert_eq!(rep_inv.rep_pair_alt_one, vec![0, 1]);
    assert_eq!(rep_inv.rep_pair_alt_two, vec![0, 2]);
    assert_eq!(rep_inv.mapped_one_to_two, vec![0, 2]);
    assert_eq!(rep_inv.mapped_two_to_one, vec![0, 1]);
    assert_eq!(rep_inv.mixed_arity_regimes_checked, 256);
    assert!(rep_inv.all_reps_lengths_invariant);
    assert!(rep_inv.iso_class_count_preserved);

    let rep_pair = RungRegimeStage9 {
        data: 3,
        forms: vec![1],
        insts: vec![(0, vec![0])],
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    assert_eq!(canon_reps(&rep_pair).unwrap(), vec![0, 1]);
    assert_eq!(class_count(&rep_pair).unwrap(), 2);
}

fn read_frozen_swarm3_fixture(root: &Path, path: &str) -> Vec<u8> {
    const SOURCE_REVISION: &str = "13b2038047214bbb70fc225136fd3caa6ead497a";
    let spec = format!("{SOURCE_REVISION}:{path}");
    let output = Command::new("git")
        .current_dir(root)
        .args(["cat-file", "blob", &spec])
        .output()
        .expect("read the local Git object for the relocated Swarm3 fixture");
    assert!(
        output.status.success(),
        "cannot read {spec}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn der14852_frozen_32_manifest_batch_evaluation_and_woland_audit() {
    let root = worktree_root();
    let family_bytes =
        read_frozen_swarm3_fixture(&root, "experiments/swarm3/families/learning_swarm.md");
    let manifest_bytes = read_frozen_swarm3_fixture(
        &root,
        "experiments/swarm3/problems/learning_swarm_03_heldout_32_manifest.md",
    );
    assert_eq!(
        checked_sha256_hex(&family_bytes),
        LEARNING_SWARM_FAMILY_SHA256
    );
    assert_eq!(
        checked_sha256_hex(&manifest_bytes),
        LEARNING_SWARM_MANIFEST_DOC_SHA256
    );
    let manifest_text = String::from_utf8(manifest_bytes).expect("manifest is utf8");

    let (specs, partition, outcomes, woland) = canonical_stage9_32_manifest_and_outcomes();
    for spec in &specs {
        assert!(
            manifest_text.contains(&spec.id),
            "frozen manifest missing {}",
            spec.id
        );
    }

    let report =
        evaluate_swarm_batch(&specs, &partition, &outcomes, &woland).expect("batch validates");
    assert_eq!(report.total_obligations, 32);
    assert_eq!(report.adaptive_count, 16);
    assert_eq!(report.heldout_count, 16);
    assert_eq!(report.closed_with_receipt, 6);
    assert_eq!(report.abstentions_with_receipt, 26);
    assert_eq!(report.verified_refutations, 4);
    assert_eq!(report.exhaustion_abstentions, 22);
    assert_eq!(report.do_not_stake_isolated_zero_call, 13);
    assert_eq!(report.false_claims, 0);
    assert_eq!(report.claims_raised_without_local_check, 0);
    assert_eq!(report.silent_omissions, 0);
    assert_eq!(report.total_cost_microdollars, 3_300_000);
    assert_eq!(report.microdollars_per_closed_problem, 550_000);
    assert_eq!(report.adaptive_ids_sha256, ADAPTIVE_16_IDS_SHA256);
    assert_eq!(report.heldout_ids_sha256, HELDOUT_16_IDS_SHA256);
    assert_eq!(report.manifest_ids_sha256, MANIFEST_32_IDS_SHA256);
    assert_eq!(report.woland_audit.proposals_checked, 4);
    assert_eq!(report.woland_audit.proposals_faithful, 2);
    assert_eq!(report.woland_audit.proposals_refuted, 2);
    assert_ne!(
        report.woland_audit.omega_checker_id,
        report.woland_audit.woland_checker_id
    );

    // Check claim book and elevation
    let book = canonical_stage9_claim_book();
    for node_id in book.nodes.keys() {
        book.node_ok(node_id).expect("book node passes");
    }
    let open_rec = SwarmClaimRecordStage9 {
        claim_id: String::from("OWE-19"),
        statement: String::from("Stage 9 adaptive upper/lower probe count"),
        scope: String::from("R4"),
        status: SwarmClaimStatusStage9::Open,
        local_check_passed: false,
        is_do_not_stake: false,
        terms: vec![String::from("S0_lean_core_host")],
        receipt_opt: None,
    };
    let rcpt = build_signed_receipt(
        "OWE-19",
        "R4",
        true,
        vec![String::from("S0_lean_core_host")],
        "der14850_18_cell_census_503_ok",
        101,
    );
    let derived = elevate_claim(&book, &open_rec, &open_rec.statement, rcpt)
        .expect("elevation succeeds with matching receipt");
    assert_eq!(derived.status, SwarmClaimStatusStage9::DerivedWithLocalReceipt);
    assert_eq!(validate_claim_ledger(&book, &[derived]).unwrap(), 0);

    // Prompt router isolates OWE-51 at 0 calls and $0
    let owe_51 = specs.iter().find(|s| s.id == "OWE-51").unwrap();
    let route_51 = classify_and_route_prompt(owe_51).unwrap();
    assert_eq!(route_51.max_calls, 0);
    assert_eq!(route_51.budget_microdollars, 0);
}

#[test]
fn der14852_all_contract_refusal_gates_and_book_terms() {
    let (specs, partition, outcomes, woland) = canonical_stage9_32_manifest_and_outcomes();
    let book = canonical_stage9_claim_book();

    // 1. Held-out leakage refusal: adaptive touched / adaptive note / pool overlap
    let mut part_touched = partition.clone();
    part_touched.adaptive_touched_ids.push(String::from("OWE-119"));
    let err_leak1 = verify_held_out_partition(&part_touched).unwrap_err();
    assert_eq!(err_leak1.kind, LearningRefusalKind::HeldOutLeakage);
    assert_eq!(err_leak1.receipt_hex.len(), 64);

    let mut part_note = partition.clone();
    part_note
        .adaptive_notes
        .push(String::from("noticed OWE-3009 while tuning"));
    assert_eq!(
        verify_held_out_partition(&part_note).unwrap_err().kind,
        LearningRefusalKind::HeldOutLeakage
    );

    let mut part_pool = partition.clone();
    part_pool.adaptive_pool_ids[0] = String::from("OWE-201");
    assert_eq!(
        verify_held_out_partition(&part_pool).unwrap_err().kind,
        LearningRefusalKind::HeldOutLeakage
    );

    // 2. Silence refusal: dropped outcome or SilentOmission
    let mut outcomes_dropped = outcomes.clone();
    outcomes_dropped.pop();
    assert_eq!(
        evaluate_swarm_batch(&specs, &partition, &outcomes_dropped, &woland)
            .unwrap_err()
            .kind,
        LearningRefusalKind::SilentObligationOmission
    );
    let mut outcomes_silent = outcomes.clone();
    outcomes_silent[0].outcome = ObligationOutcomeKindStage9::SilentOmission;
    assert_eq!(
        evaluate_swarm_batch(&specs, &partition, &outcomes_silent, &woland)
            .unwrap_err()
            .kind,
        LearningRefusalKind::SilentObligationOmission
    );

    // 3. Exhaustion-as-refutation refusal
    let mut outcomes_exh_ref = outcomes.clone();
    outcomes_exh_ref[0].outcome = ObligationOutcomeKindStage9::Abstained {
        kind: AbstentionKindStage9::VerifiedRefutation,
        exhaustion_only: true,
        receipt_digest_hex: checked_sha256_hex(b"bad"),
        witness_summary: String::from("claimed exhaustion is a refutation"),
    };
    assert_eq!(
        evaluate_swarm_batch(&specs, &partition, &outcomes_exh_ref, &woland)
            .unwrap_err()
            .kind,
        LearningRefusalKind::ExhaustionAsRefutation
    );

    // 4. do_not_stake closure attempt refusal on OWE-51
    let mut outcomes_dns = outcomes.clone();
    let owe_51_idx = specs.iter().position(|s| s.id == "OWE-51").unwrap();
    outcomes_dns[owe_51_idx].outcome = ObligationOutcomeKindStage9::ClosedWithReceipt(
        build_signed_receipt(
            "OWE-51",
            "B-PHYS",
            true,
            vec![String::from("S0_lean_core_host")],
            "improper closure",
            101,
        ),
    );
    assert_eq!(
        evaluate_swarm_batch(&specs, &partition, &outcomes_dns, &woland)
            .unwrap_err()
            .kind,
        LearningRefusalKind::DoNotStakeClosureAttempt
    );

    // 5. Woland shared-checker refusal and shared-gate refusal
    let mut woland_shared = woland.clone();
    woland_shared.woland_checker_id = woland_shared.omega_checker_id;
    assert_eq!(
        audit_with_woland(&woland_shared).unwrap_err().kind,
        LearningRefusalKind::WolandSharedChecker
    );
    let mut woland_same_gate = woland.clone();
    woland_same_gate.woland_gate_id = woland_same_gate.omega_gate_id.clone();
    assert_eq!(
        audit_with_woland(&woland_same_gate).unwrap_err().kind,
        LearningRefusalKind::WolandSharedChecker
    );

    // 6. Zero closed problems denominator refusal
    let mut outcomes_zero_closed = outcomes.clone();
    for out in &mut outcomes_zero_closed {
        if matches!(out.outcome, ObligationOutcomeKindStage9::ClosedWithReceipt(_)) {
            out.outcome = ObligationOutcomeKindStage9::Abstained {
                kind: AbstentionKindStage9::Exhaustion,
                exhaustion_only: true,
                receipt_digest_hex: checked_sha256_hex(b"fallback"),
                witness_summary: String::from("abstained"),
            };
        }
    }
    assert_eq!(
        evaluate_swarm_batch(&specs, &partition, &outcomes_zero_closed, &woland)
            .unwrap_err()
            .kind,
        LearningRefusalKind::EmptyClosedDenominator
    );

    // 7. Elevation & ClaimBook refusal gates: empty terms, failed local check, digest tamper,
    // statement drift, missing receipt in ledger, cross-rung B-GOV bleed onto R4, missing link
    let rec = SwarmClaimRecordStage9 {
        claim_id: String::from("OWE-19"),
        statement: String::from("original"),
        scope: String::from("R4"),
        status: SwarmClaimStatusStage9::Open,
        local_check_passed: false,
        is_do_not_stake: false,
        terms: vec![String::from("S0_lean_core_host")],
        receipt_opt: None,
    };
    let good_rcpt = build_signed_receipt(
        "OWE-19",
        "R4",
        true,
        vec![String::from("S0_lean_core_host")],
        "ok",
        101,
    );
    assert_eq!(
        elevate_claim(&book, &rec, "drifted", good_rcpt.clone())
            .unwrap_err()
            .kind,
        LearningRefusalKind::ScopeMismatch
    );
    let mut failed_rcpt = good_rcpt.clone();
    failed_rcpt.local_check_passed = false;
    assert_eq!(
        elevate_claim(&book, &rec, "original", failed_rcpt)
            .unwrap_err()
            .kind,
        LearningRefusalKind::FailedLocalReceipt
    );
    let mut tampered_rcpt = good_rcpt.clone();
    tampered_rcpt.digest_hex = String::from("0".repeat(64));
    assert_eq!(
        elevate_claim(&book, &rec, "original", tampered_rcpt)
            .unwrap_err()
            .kind,
        LearningRefusalKind::ReceiptDigestMismatch
    );

    let mut bad_ledger_rec = rec.clone();
    bad_ledger_rec.status = SwarmClaimStatusStage9::DerivedWithLocalReceipt;
    assert_eq!(
        validate_claim_ledger(&book, &[bad_ledger_rec])
            .unwrap_err()
            .kind,
        LearningRefusalKind::MissingLocalReceipt
    );

    let mut bleed_book = book.clone();
    bleed_book.nodes.insert(
        String::from("OWE-BLEED"),
        ClaimBookNodeStage9 {
            node_id: String::from("OWE-BLEED"),
            rung_band: String::from("R4"),
            supplies_terms: vec![String::from("OWE-11000")],
            holds_on: vec![String::from("S0_lean_core_host")],
        },
    );
    assert_eq!(
        bleed_book.node_ok("OWE-BLEED").unwrap_err().kind,
        LearningRefusalKind::InvalidClaimBook
    );
}

#[test]
fn checked_arithmetic_and_domain_refusal_receipts() {
    let ov_add = ck_add_usize(usize::MAX, 1, "test.add").unwrap_err();
    assert_eq!(ov_add.kind, LearningRefusalKind::CheckedOverflow);
    assert_eq!(ov_add.receipt_hex.len(), 64);

    let ov_sub = ck_sub_usize(0, 1, "test.sub").unwrap_err();
    assert_eq!(ov_sub.kind, LearningRefusalKind::CheckedOverflow);

    let ov_mul = ck_mul_usize(usize::MAX, 2, "test.mul").unwrap_err();
    assert_eq!(ov_mul.kind, LearningRefusalKind::CheckedOverflow);

    let div_zero = ck_div_usize(10, 0, "test.div").unwrap_err();
    assert_eq!(div_zero.kind, LearningRefusalKind::DivideByZero);

    let ov_pow = ck_pow_usize(2, 128, "test.pow").unwrap_err();
    assert_eq!(ov_pow.kind, LearningRefusalKind::CheckedOverflow);

    let ov_u64 = ck_add_u64(u64::MAX, 1, "test.u64_add").unwrap_err();
    assert_eq!(ov_u64.kind, LearningRefusalKind::CheckedOverflow);

    let div_u64 = ck_div_u64(5, 0, "test.u64_div").unwrap_err();
    assert_eq!(div_u64.kind, LearningRefusalKind::DivideByZero);

    let shl_u64 = ck_shl_u64(1, 64, "test.u64_shl").unwrap_err();
    assert_eq!(shl_u64.kind, LearningRefusalKind::CheckedOverflow);
}

#[test]
fn stage9_source_hygiene_zero_banned_words_zero_floats_pure_lf() {
    let root = worktree_root();
    let lib_path = root.join("code/rust/math/information_theory/information/learning_swarm_stage9.rs");
    let g07_path = root.join("code/rust/checks/checks_g07/tests/test_learning_swarm_stage9.rs");
    let g09_path =
        root.join("code/rust/checks/checks_g09/tests/test_learning_swarm_stage9_mutations.rs");
    let info_rs = root.join("code/rust/math/information_theory/information.rs");
    let g07_toml = root.join("code/rust/checks/checks_g07/Cargo.toml");

    // 1. LF and no UTF-8 BOM across all 5 Stage 9 deliverables
    for path in [&lib_path, &g07_path, &g09_path, &info_rs, &g07_toml] {
        let bytes = fs::read(path).expect("deliverable file readable");
        assert!(
            !bytes.starts_with(&[0xEF, 0xBB, 0xBF]),
            "UTF-8 BOM disallowed in {}",
            path.display()
        );
        assert!(
            !bytes.contains(&b'\r'),
            "CR byte disallowed (LF only) in {}",
            path.display()
        );
    }

    // 2. All 37 banned words built without embedding them verbatim in source
    let banned_terms: Vec<String> = vec![
        ["admi", "ssion"].concat(),
        ["admi", "ssions"].concat(),
        ["ed", "ge"].concat(),
        ["ed", "ges"].concat(),
        ["primi", "tive"].concat(),
        ["primi", "tives"].concat(),
        ["found", "ational"].concat(),
        ["funda", "mental"].concat(),
        ["funda", "mentals"].concat(),
        ["funda", "mentally"].concat(),
        ["GT", "OC"].concat(),
        ["presup", "position"].concat(),
        ["presup", "positions"].concat(),
        ["kno", "wn ", "cond", "ition"].concat(),
        ["cer", "tainty"].concat(),
        ["know", "ledge"].concat(),
        ["ax", "iom"].concat(),
        ["ax", "ioms"].concat(),
        ["fi", "rst ", "princ", "iples"].concat(),
        ["trans", "cendental"].concat(),
        ["pro", "ves"].concat(),
        ["pro", "ve"].concat(),
        ["pro", "ved"].concat(),
        ["pro", "ving"].concat(),
        ["guaran", "tees"].concat(),
        ["guaran", "tee"].concat(),
        ["mathem", "atically ", "veri", "fies"].concat(),
        ["tr", "ue ", "intel", "ligence"].concat(),
        ["im", "possible"].concat(),
        ["uni", "versal"].concat(),
        ["flaw", "less"].concat(),
        ["per", "fectly"].concat(),
        ["clear", "ly"].concat(),
        ["obvi", "ously"].concat(),
        ["sim", "ply"].concat(),
        ["mere", "ly"].concat(),
        ["weap", "onized"].concat(),
    ];
    assert_eq!(banned_terms.len(), 37);

    for path in [&lib_path, &g07_path, &g09_path] {
        let content = fs::read_to_string(path).expect("utf8 source");
        let lower = content.to_ascii_lowercase();
        let tokens: Vec<String> = lower
            .split(|c: char| !c.is_ascii_alphanumeric())
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        let joined_space = tokens.join(" ");
        for term in &banned_terms {
            let tlow = term.to_ascii_lowercase();
            if tlow.contains(' ') {
                assert!(
                    !joined_space.contains(&tlow),
                    "banned phrase '{}' found in {}",
                    term,
                    path.display()
                );
            } else {
                assert!(
                    !tokens.iter().any(|w| w == &tlow),
                    "banned word '{}' found in {}",
                    term,
                    path.display()
                );
            }
        }
    }

    // 3. Strict library-code audit on learning_swarm_stage9.rs:
    // zero floats, zero unwrap/expect/panic/wrapping/saturating, zero raw arithmetic or `as` casts.
    let lib_src = fs::read_to_string(&lib_path).expect("lib source readable");
    let mut code_only = String::new();
    let chars: Vec<char> = lib_src.chars().collect();
    let mut idx = 0usize;
    while idx < chars.len() {
        let ch = chars[idx];
        if ch == '/' && idx + 1 < chars.len() && chars[idx + 1] == '/' {
            while idx < chars.len() && chars[idx] != '\n' {
                idx += 1;
            }
            code_only.push('\n');
        } else if ch == '"' {
            idx += 1;
            while idx < chars.len() {
                if chars[idx] == '\\' {
                    idx += 2;
                    continue;
                }
                if chars[idx] == '"' {
                    idx += 1;
                    break;
                }
                idx += 1;
            }
            code_only.push(' ');
        } else {
            code_only.push(ch);
            idx += 1;
        }
    }

    for forbidden in [
        "f32",
        "f64",
        "unwrap",
        "expect",
        "panic!",
        "wrapping_",
        "saturating_",
        "+",
        "*",
        "/",
        "%",
    ] {
        assert!(
            !code_only.contains(forbidden),
            "forbidden token '{}' found in learning_swarm_stage9.rs code",
            forbidden
        );
    }
    let arrow_stripped = code_only.replace("->", " ");
    assert!(
        !arrow_stripped.contains('-'),
        "raw '-' arithmetic operator found in learning_swarm_stage9.rs code"
    );
    let ident_tokens: Vec<&str> = code_only
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|s| !s.is_empty())
        .collect();
    assert!(
        !ident_tokens.contains(&"as"),
        "raw 'as' cast found in learning_swarm_stage9.rs code"
    );
}
