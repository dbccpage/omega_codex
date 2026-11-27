//! Finite checks for Stage 10 (`DER-14900` and `DER-14901`),
//! Rust module `omega_codex_kernels::spine::own_language_stage10`.
//!
//! Scope: exact integer replay of the Held-Out-Hash-Bound Self-Update
//! Adoption Gate (`DER-14900`), chain transitivity, contract bridge, all five
//! single-fault refusal classes with SHA-256 refusal receipts, exhaustive
//! `16`-table `Fin 2 -> Fin 2 -> bool` unanchored self-certifier diagonal
//! census, `256`-pair adoption grid census, exact `57`-mark `278`-rule
//! `checkerRules` finite rewrite system (`DER-14901`), step-by-step concrete
//! `Step` replays for acceptance and all negative controls, and exhaustive
//! `178,850`-tuple small parity census against `own_language::check`.

use std::collections::BTreeSet;

use omega_codex_kernels::spine::own_language::{check as own_check, Rules, Word};
use omega_codex_kernels::spine::own_language_stage10::{
    active_count, adopt_chain_bool, adopt_update_bool, all_marks_ok, check_via_checker_rules,
    checker_rules, ck_add_u32, ck_add_u64, ck_add_usize, ck_div_u64, ck_div_usize, ck_mul_u64,
    ck_mul_usize, ck_sub_u32, ck_sub_u64, ck_sub_usize, ck_u32_from_usize, ck_u64_from_usize,
    ck_usize_from_u32, ck_usize_from_u64, encode_checker_word, encode_nat, encode_rules,
    encode_word, evaluate_self_update_chain, evaluate_self_update_gate, execute_checker_zipper,
    held_out_disjoint_bool, replay_checker_steps_full, run_adoption_grid_256_census,
    run_diagonal_16_census, run_exhaustive_small_parity_census, stage10_positive_chain,
    step_word_once, unverified_elevation_count, valid_snapshot_bool, BatchOutcomeKindStage10,
    ClaimRecordStage10, ClaimStatusStage10, HeldOutEvalRecordStage10,
    HeldOutPartitionStage10, Mark, RuleLookupTable, Stage10RefusalKind, TwoStateEvalTable,
    ALL_ACTIVE_MARKS, ALL_LEFT_ACTIVE_MARKS, ALL_PASSIVE_MARKS, ALL_RIGHT_ACTIVE_MARKS,
    CHECKER_RULES_EXPECTED_LEN, DEFAULT_CHECKER_STEP_LIMIT, MARK_ALPHABET_SIZE, MAX_UNARY_MARK,
    STAGE10_ANCHOR_HASH,
};

#[test]
fn der14900_adoption_gate_chain_refusals_and_contracts() {
    assert_eq!(STAGE10_ANCHOR_HASH, 41_221);
    let chain = stage10_positive_chain();
    assert!(adopt_chain_bool(STAGE10_ANCHOR_HASH, &chain));

    let chain_receipt = evaluate_self_update_chain(STAGE10_ANCHOR_HASH, &chain)
        .expect("positive 3-snapshot chain accepted");
    assert!(chain_receipt.verify_integrity());
    assert_eq!(chain_receipt.held_out_hash, STAGE10_ANCHOR_HASH);
    assert_eq!(chain_receipt.initial_version, 1);
    assert_eq!(chain_receipt.adopted_version, 3);
    assert_eq!(chain_receipt.initial_closed, 6);
    assert_eq!(chain_receipt.final_closed, 11);
    assert_eq!(chain_receipt.step_count, 2);
    assert_eq!(chain_receipt.receipt_hex.len(), 64);

    // Singleton chain and empty chain
    let single_receipt = evaluate_self_update_chain(STAGE10_ANCHOR_HASH, &chain[..1])
        .expect("singleton valid chain accepted");
    assert!(single_receipt.verify_integrity());
    assert_eq!(single_receipt.step_count, 0);
    assert_eq!(single_receipt.initial_closed, 6);
    assert_eq!(single_receipt.final_closed, 6);

    let empty_err = evaluate_self_update_chain(STAGE10_ANCHOR_HASH, &[])
        .expect_err("empty chain refused");
    assert_eq!(empty_err.kind, Stage10RefusalKind::EmptyUpdateChain);
    assert!(empty_err.verify_integrity());

    // Reflexivity and transitivity
    assert!(adopt_update_bool(STAGE10_ANCHOR_HASH, &chain[0], &chain[0]));
    let refl_r = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[0], &chain[0])
        .expect("reflexive step accepted");
    assert!(refl_r.verify_integrity());

    let step_01 = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[0], &chain[1])
        .expect("step 0->1 accepted");
    assert!(step_01.verify_integrity());
    let step_12 = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[1], &chain[2])
        .expect("step 1->2 accepted");
    assert!(step_12.verify_integrity());
    let step_02 = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[0], &chain[2])
        .expect("transitive step 0->2 accepted");
    assert!(step_02.verify_integrity());
    assert!(step_02.initial_closed <= step_02.final_closed);

    // All five single-fault refusal controls from stage10Snap1
    let mut bad_hash = chain[1];
    bad_hash.held_out_hash = 99_999;
    let mut bad_disj = chain[1];
    bad_disj.adaptive_selection_disjoint = false;
    let mut bad_reg = chain[1];
    bad_reg.closed_with_receipt = 5;
    let mut bad_fc = chain[1];
    bad_fc.false_claims = 1;
    let mut bad_unv = chain[1];
    bad_unv.raised_without_local_check = 1;

    let controls = [
        (bad_hash, Stage10RefusalKind::HeldOutHashMismatch),
        (bad_disj, Stage10RefusalKind::AdaptiveSelectionLeakage),
        (bad_reg, Stage10RefusalKind::ClosedCountRegression),
        (bad_fc, Stage10RefusalKind::NonzeroFalseClaims),
        (bad_unv, Stage10RefusalKind::UnverifiedElevation),
    ];
    for (bad, expected_kind) in controls {
        assert!(!adopt_update_bool(STAGE10_ANCHOR_HASH, &chain[0], &bad));
        let err = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[0], &bad)
            .expect_err("single-fault snapshot must be refused");
        assert_eq!(err.kind, expected_kind);
        assert!(err.verify_integrity());
        assert_eq!(err.receipt_hex.len(), 64);

        // Also check rejection inside a 3-step chain and when fault is e0 (except closed regression to higher 11)
        if expected_kind != Stage10RefusalKind::ClosedCountRegression {
            assert!(!adopt_update_bool(STAGE10_ANCHOR_HASH, &bad, &chain[2]));
        } else {
            assert!(adopt_update_bool(STAGE10_ANCHOR_HASH, &bad, &chain[2]));
        }
        let broken_chain = [chain[0], bad, chain[2]];
        assert!(!adopt_chain_bool(STAGE10_ANCHOR_HASH, &broken_chain));
        let chain_err = evaluate_self_update_chain(STAGE10_ANCHOR_HASH, &broken_chain)
            .expect_err("broken chain must be refused");
        assert!(chain_err.verify_integrity());
    }

    // Contract bridge: HeldOutEvalRecordStage10 + ClaimRecordStage10 -> EvalSnapshotStage10
    let clean_claims = vec![
        ClaimRecordStage10 {
            claim_id: String::from("DER-14900"),
            status: ClaimStatusStage10::DerivedWithLocalReceipt,
            local_check_passed: true,
            has_receipt: true,
        },
        ClaimRecordStage10 {
            claim_id: String::from("OWE-63"),
            status: ClaimStatusStage10::Owed,
            local_check_passed: false,
            has_receipt: false,
        },
        ClaimRecordStage10 {
            claim_id: String::from("OWE-24"),
            status: ClaimStatusStage10::Abstained,
            local_check_passed: false,
            has_receipt: true,
        },
    ];
    let unv_clean = unverified_elevation_count(&clean_claims).expect("clean claims count");
    assert_eq!(unv_clean, 0);

    let clean_part = HeldOutPartitionStage10 {
        adaptive_pool_ids: vec![String::from("OWE-1"), String::from("OWE-2")],
        heldout_ids: vec![String::from("OWE-3"), String::from("OWE-4")],
        adaptive_touched_ids: vec![String::from("OWE-1")],
    };
    assert!(held_out_disjoint_bool(&clean_part));

    let rec = HeldOutEvalRecordStage10 {
        version: 4,
        held_out_hash: STAGE10_ANCHOR_HASH,
        partition: clean_part,
        batch_outcomes: vec![
            BatchOutcomeKindStage10::ClosedWithReceipt;
            12
        ],
        false_claims: 0,
        raised_without_local_check: unv_clean,
    };
    let snap4 = rec.to_eval_snapshot().expect("project snapshot");
    assert!(valid_snapshot_bool(STAGE10_ANCHOR_HASH, &snap4));
    assert_eq!(snap4.closed_with_receipt, 12);
    let r34 = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &chain[2], &snap4)
        .expect("contract-backed snapshot step 3->4 accepted");
    assert!(r34.verify_integrity());

    // Leakage in partition and unverified elevation in claims both force refusal
    let leaky_part = HeldOutPartitionStage10 {
        adaptive_pool_ids: vec![String::from("OWE-1")],
        heldout_ids: vec![String::from("OWE-3")],
        adaptive_touched_ids: vec![String::from("OWE-3")],
    };
    assert!(!held_out_disjoint_bool(&leaky_part));
    let leaky_rec = HeldOutEvalRecordStage10 {
        version: 5,
        held_out_hash: STAGE10_ANCHOR_HASH,
        partition: leaky_part,
        batch_outcomes: vec![BatchOutcomeKindStage10::ClosedWithReceipt; 12],
        false_claims: 0,
        raised_without_local_check: 0,
    };
    let leaky_snap = leaky_rec.to_eval_snapshot().expect("leaky snapshot");
    let leak_err = evaluate_self_update_gate(STAGE10_ANCHOR_HASH, &snap4, &leaky_snap)
        .expect_err("held-out overlap refused");
    assert_eq!(leak_err.kind, Stage10RefusalKind::AdaptiveSelectionLeakage);

    let unverified_claims = vec![ClaimRecordStage10 {
        claim_id: String::from("FAKE-1"),
        status: ClaimStatusStage10::DerivedWithLocalReceipt,
        local_check_passed: false,
        has_receipt: true,
    }];
    assert_eq!(unverified_elevation_count(&unverified_claims).unwrap(), 1);
}

#[test]
fn der14900_diagonal_16_census_and_256_grid_census() {
    let diag = run_diagonal_16_census().expect("diagonal 16-table census");
    assert_eq!(diag.total_tables, 16);
    assert_eq!(diag.tables_with_self_cert_row, 0);
    assert_eq!(diag.tables_without_self_cert_row, 16);
    assert_eq!(diag.self_app_nonzero_false_claim_tables, 16);
    assert_eq!(diag.total_row_checks, 32);
    assert_eq!(diag.row_mismatches, 32);

    let grid = run_adoption_grid_256_census().expect("256-pair adoption grid census");
    assert_eq!(grid.total_snapshots, 16);
    assert_eq!(grid.valid_at_anchor, 2);
    assert_eq!(grid.total_pairs, 256);
    assert_eq!(grid.accepted_pairs, 3);
    assert_eq!(grid.refused_pairs, 253);
    assert_eq!(grid.refusal_receipts_verified, 253);
}

#[test]
fn der14901_checker_rules_hygiene_and_counts() {
    assert_eq!(ALL_PASSIVE_MARKS.len(), 15);
    assert_eq!(ALL_RIGHT_ACTIVE_MARKS.len(), 19);
    assert_eq!(ALL_LEFT_ACTIVE_MARKS.len(), 23);
    assert_eq!(ALL_ACTIVE_MARKS.len(), 42);

    let mut all_indices = BTreeSet::new();
    for &m in ALL_PASSIVE_MARKS.iter().chain(ALL_ACTIVE_MARKS.iter()) {
        assert!(all_indices.insert(m.index()));
    }
    assert_eq!(all_indices.len(), MARK_ALPHABET_SIZE);
    assert!(all_marks_ok().expect("all_marks_ok succeeds"));

    let rules = checker_rules();
    assert_eq!(rules.len(), CHECKER_RULES_EXPECTED_LEN);

    let table = RuleLookupTable::from_rules(&rules).expect("RuleLookupTable builds");
    for (idx, (lhs, rhs)) in rules.iter().enumerate() {
        assert_eq!(lhs.len(), 2);
        let looked = table
            .lookup(lhs[0], lhs[1])
            .expect("lookup ok")
            .expect("rule present");
        assert_eq!(looked.0, idx);
        assert_eq!(looked.1, rhs.as_slice());
    }
}

#[test]
fn der14901_concrete_step_by_step_fixtures_and_refusals() {
    let rules = checker_rules();
    let table = RuleLookupTable::from_rules(&rules).expect("table builds");
    let swap_rules: Rules = vec![(vec![1, 2], vec![2, 1])];

    let assert_trace_matches = |tape: &[Mark], expect_accept: bool, expect_refuse: bool| {
        assert_eq!(active_count(tape).unwrap(), 1);
        let (full_out, trace) = replay_checker_steps_full(&table, tape, DEFAULT_CHECKER_STEP_LIMIT)
            .expect("full step trace completes");
        let zip_out = execute_checker_zipper(&table, tape, DEFAULT_CHECKER_STEP_LIMIT)
            .expect("zipper completes");
        assert_eq!(full_out, zip_out);
        assert_eq!(full_out.accepted, expect_accept);
        assert_eq!(full_out.refused, expect_refuse);
        assert_eq!(trace.len(), full_out.steps);
        let mut cur = tape.to_vec();
        for w in &trace {
            assert_eq!(rules[w.rule_idx], (w.lhs.clone(), w.rhs.clone()));
            let end = ck_add_usize(w.offset, 2, "test.end").unwrap();
            assert_eq!(&cur[w.offset..end], w.lhs.as_slice());
            let mut rebuilt = cur[..w.offset].to_vec();
            rebuilt.extend_from_slice(&w.rhs);
            rebuilt.extend_from_slice(&cur[end..]);
            assert_eq!(rebuilt, w.next_word);
            assert!(active_count(&w.next_word).unwrap() <= 1);
            cur = w.next_word.clone();
        }
        assert_eq!(cur, full_out.final_word);
    };

    // 1. Accepted swapRules [1, 2, 2] -> [2, 2, 1] with [(0, 0), (0, 1)]
    let swap_ok = encode_checker_word(&swap_rules, &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)])
        .expect("encode swap ok");
    assert!(own_check(&swap_rules, &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]));
    assert_trace_matches(&swap_ok, true, false);

    // 2. Bad rule index (1, 0) -> [refuseMark]
    let bad_rule_idx =
        encode_checker_word(&swap_rules, &[1, 2, 2], &[1, 2, 2], &[(1, 0)]).expect("encode bad idx");
    assert!(!own_check(&swap_rules, &[1, 2, 2], &[1, 2, 2], &[(1, 0)]));
    assert_trace_matches(&bad_rule_idx, false, true);

    // 3. Bad offset (0, 1) -> [refuseMark]
    let bad_offset =
        encode_checker_word(&swap_rules, &[1, 2, 2], &[1, 2, 2], &[(0, 1)]).expect("encode bad off");
    assert!(!own_check(&swap_rules, &[1, 2, 2], &[1, 2, 2], &[(0, 1)]));
    assert_trace_matches(&bad_offset, false, true);

    // 4. Bad target [2, 1, 2] -> [refuseMark]
    let bad_target = encode_checker_word(&swap_rules, &[1, 2, 2], &[2, 1, 2], &[(0, 0), (0, 1)])
        .expect("encode bad target");
    assert!(!own_check(&swap_rules, &[1, 2, 2], &[2, 1, 2], &[(0, 0), (0, 1)]));
    assert_trace_matches(&bad_target, false, true);

    // 5. Truncated mid-move after i = 0 -> [refuseMark]
    let mut trunc_move = vec![Mark::BL];
    trunc_move.extend(encode_word(&[2, 2, 1]).unwrap());
    trunc_move.extend([Mark::BTW, Mark::CurW]);
    trunc_move.extend(encode_word(&[1, 2, 2]).unwrap());
    trunc_move.extend([Mark::BWR, Mark::CurR]);
    trunc_move.extend(encode_rules(&swap_rules).unwrap());
    trunc_move.extend([Mark::BRC, Mark::HStep]);
    trunc_move.extend(encode_nat(0).unwrap());
    trunc_move.push(Mark::BR);
    assert_trace_matches(&trunc_move, false, true);

    // 6. Truncated mid-rule-index ([U, BR] without wSep) -> [refuseMark]
    let mut trunc_idx = vec![Mark::BL];
    trunc_idx.extend(encode_word(&[2, 2, 1]).unwrap());
    trunc_idx.extend([Mark::BTW, Mark::CurW]);
    trunc_idx.extend(encode_word(&[1, 2, 2]).unwrap());
    trunc_idx.extend([Mark::BWR, Mark::CurR]);
    trunc_idx.extend(encode_rules(&swap_rules).unwrap());
    trunc_idx.extend([Mark::BRC, Mark::HStep, Mark::U, Mark::BR]);
    assert_trace_matches(&trunc_idx, false, true);

    // 7. Empty LHS rule ([], [1]) with offset k = 5 >= w.len() = 1 clamping -> [acceptMark]
    let append_empty_lhs: Rules = vec![(vec![], vec![1])];
    assert!(own_check(&append_empty_lhs, &[2], &[2, 1], &[(0, 5)]));
    let clamped_ok = encode_checker_word(&append_empty_lhs, &[2], &[2, 1], &[(0, 5)])
        .expect("encode empty lhs");
    assert_trace_matches(&clamped_ok, true, false);

    // 8. Malformed certificate/tape marks trigger WipeRefR -> [refuseMark]
    let malformed_mark_hstep = vec![Mark::BL, Mark::HStep, Mark::UMark, Mark::BR];
    assert_trace_matches(&malformed_mark_hstep, false, true);
    let malformed_mark_hidx = vec![Mark::BL, Mark::HIdx, Mark::RMid, Mark::BR];
    assert_trace_matches(&malformed_mark_hidx, false, true);
    let malformed_mark_hreadk = vec![Mark::BL, Mark::HReadK, Mark::REnd, Mark::BR];
    assert_trace_matches(&malformed_mark_hreadk, false, true);

    // Non-terminal passive word [BL, BR] has 0 active marks and does not reach accept or refuse
    let passive_only = execute_checker_zipper(&table, &[Mark::BL, Mark::BR], 10).unwrap();
    assert!(!passive_only.accepted && !passive_only.refused);
    assert_eq!(passive_only.steps, 0);
}

#[test]
fn der14901_exhaustive_small_parity_census_and_two_rule_sample() {
    let table = RuleLookupTable::from_rules(&checker_rules()).expect("table builds");
    let census = run_exhaustive_small_parity_census(&table).expect("exhaustive parity census");

    assert_eq!(census.one_rule_systems_checked, 50);
    assert_eq!(census.start_words_checked, 7);
    assert_eq!(census.target_words_checked, 7);
    assert_eq!(census.certificates_checked, 73);
    assert_eq!(census.total_tuples_checked, 178_850);
    let sum = ck_add_usize(census.accepted_matches, census.refused_matches, "sum").unwrap();
    assert_eq!(sum, 178_850);
    assert!(census.accepted_matches > 0);
    assert!(census.refused_matches > 100_000);
    assert!(census.max_steps_observed < DEFAULT_CHECKER_STEP_LIMIT);
    println!(
        "PARITY_CENSUS_1RULE: tuples={} accepted={} refused={} max_steps={}",
        census.total_tuples_checked,
        census.accepted_matches,
        census.refused_matches,
        census.max_steps_observed
    );

    // Verify full-word step trace agrees with zipper across all 50 one-rule systems on a concrete query
    let words = [vec![], vec![0], vec![1], vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]];
    let mut one_rule_full_checked = 0usize;
    let mut systems_all: Vec<Rules> = vec![vec![]];
    for l in &words {
        for r in &words {
            systems_all.push(vec![(l.clone(), r.clone())]);
        }
    }
    for rl in &systems_all {
        let tape = encode_checker_word(rl, &[0, 1], &[1, 0], &[(0, 0)]).unwrap();
        let (full_out, _) =
            replay_checker_steps_full(&table, &tape, DEFAULT_CHECKER_STEP_LIMIT).unwrap();
        let zip_out = execute_checker_zipper(&table, &tape, DEFAULT_CHECKER_STEP_LIMIT).unwrap();
        assert_eq!(full_out, zip_out);
        assert_eq!(full_out.accepted, own_check(rl, &[0, 1], &[1, 0], &[(0, 0)]));
        one_rule_full_checked = ck_add_usize(one_rule_full_checked, 1, "full_chk").unwrap();
    }
    assert_eq!(one_rule_full_checked, 50);

    // Exhaustive 2-rule parity over length <= 1 sides over {0, 1} (3 * 3 = 9 rules -> 81 pairs)
    let short_words: Vec<Word> = vec![vec![], vec![0], vec![1]];
    let mut single_rules = Vec::new();
    for l in &short_words {
        for r in &short_words {
            single_rules.push((l.clone(), r.clone()));
        }
    }
    let mut two_rule_tuples = 0usize;
    let two_moves = [(0u32, 0u32), (0, 1), (1, 0), (2, 0)];
    for r0 in &single_rules {
        for r1 in &single_rules {
            let rl: Rules = vec![r0.clone(), r1.clone()];
            for s in &short_words {
                for t in &short_words {
                    for &m in &two_moves {
                        let expected = own_check(&rl, s, t, &[m]);
                        let out = check_via_checker_rules(
                            &table,
                            &rl,
                            s,
                            t,
                            &[m],
                            DEFAULT_CHECKER_STEP_LIMIT,
                        )
                        .unwrap();
                        assert_eq!(out.accepted, expected);
                        assert_eq!(out.refused, !expected);
                        two_rule_tuples = ck_add_usize(two_rule_tuples, 1, "two_rule").unwrap();
                    }
                }
            }
        }
    }
    // 81 * 3 * 3 * 4 = 2916 tuples
    assert_eq!(two_rule_tuples, 2_916);
}

#[test]
fn checked_arithmetic_and_domain_boundary_refusal_receipts() {
    let refusals = [
        ck_add_usize(usize::MAX, 1, "u_add").unwrap_err(),
        ck_sub_usize(0, 1, "u_sub").unwrap_err(),
        ck_mul_usize(usize::MAX, 2, "u_mul").unwrap_err(),
        ck_div_usize(9, 0, "u_div").unwrap_err(),
        ck_add_u64(u64::MAX, 1, "u64_add").unwrap_err(),
        ck_sub_u64(0, 1, "u64_sub").unwrap_err(),
        ck_mul_u64(u64::MAX, 2, "u64_mul").unwrap_err(),
        ck_div_u64(9, 0, "u64_div").unwrap_err(),
        ck_add_u32(u32::MAX, 1, "u32_add").unwrap_err(),
        ck_sub_u32(0, 1, "u32_sub").unwrap_err(),
        ck_u32_from_usize(usize::MAX, "u32_from_usize").unwrap_err(),
        ck_u64_from_usize(usize::MAX, "u64_from_usize").ok().map_or_else(
            || {
                // On 64-bit targets usize == u64, so trigger overflow via u32 conversion check
                ck_u32_from_usize(usize::MAX, "fallback").unwrap_err()
            },
            |_| ck_u32_from_usize(usize::MAX, "u64_target_64bit").unwrap_err(),
        ),
        TwoStateEvalTable::from_code(16).unwrap_err(),
        TwoStateEvalTable::from_code(0).unwrap().eval(2, 0).unwrap_err(),
        encode_nat(MAX_UNARY_MARK + 1).unwrap_err(),
    ];

    for r in &refusals {
        assert!(r.verify_integrity());
        assert_eq!(r.receipt_hex.len(), 64);
    }

    // Conversion round-trips on valid bounds
    assert_eq!(ck_usize_from_u32(42, "u32").unwrap(), 42);
    assert_eq!(ck_usize_from_u64(42, "u64").unwrap(), 42);
    assert_eq!(ck_u64_from_usize(42, "usize").unwrap(), 42);

    // Checker step limit, multi-active non-determinism, and malformed rule table refusals
    let table = RuleLookupTable::from_rules(&checker_rules()).unwrap();
    let swap_rules: Rules = vec![(vec![1, 2], vec![2, 1])];
    let swap_tape =
        encode_checker_word(&swap_rules, &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]).unwrap();

    let step_limit_err = execute_checker_zipper(&table, &swap_tape, 2).unwrap_err();
    assert_eq!(
        step_limit_err.kind,
        Stage10RefusalKind::CheckerStepLimitExceeded
    );
    assert!(step_limit_err.verify_integrity());

    let two_active = vec![Mark::BL, Mark::HStep, Mark::U, Mark::HStep, Mark::BR];
    let nd_zip = execute_checker_zipper(&table, &two_active, 10).unwrap_err();
    assert_eq!(nd_zip.kind, Stage10RefusalKind::CheckerNonDeterministic);
    assert!(nd_zip.verify_integrity());

    let nd_full = step_word_once(&table, &two_active).unwrap_err();
    assert_eq!(nd_full.kind, Stage10RefusalKind::CheckerNonDeterministic);
    assert!(nd_full.verify_integrity());

    let dup_rules = vec![
        (vec![Mark::HStep, Mark::U], vec![Mark::HAdvR]),
        (vec![Mark::HStep, Mark::U], vec![Mark::HSeekR]),
    ];
    let dup_err = RuleLookupTable::from_rules(&dup_rules).unwrap_err();
    assert_eq!(dup_err.kind, Stage10RefusalKind::CheckerNonDeterministic);
    assert!(dup_err.verify_integrity());

    let bad_len_rules = vec![(vec![Mark::HStep], vec![Mark::AcceptMark])];
    let bad_len_err = RuleLookupTable::from_rules(&bad_len_rules).unwrap_err();
    assert_eq!(bad_len_err.kind, Stage10RefusalKind::MalformedCheckerWord);
    assert!(bad_len_err.verify_integrity());
}
