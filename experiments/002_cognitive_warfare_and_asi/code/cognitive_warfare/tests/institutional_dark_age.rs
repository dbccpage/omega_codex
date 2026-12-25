//! Independent decisive test suite and AST-02 observer-completion standalone tests
//! for the institutional_dark_age derivation slice.

use inquiry_boundary::institutional_dark_age::*;

#[test]
#[allow(non_snake_case)]
fn test_absent_ticket_returns_NotReviewed_and_delivered_agreement_returns_Agrees_read_charges_final_books() {
    let key = "S7/d";
    let m_archive = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut absent = initial_desk(key, Band::M, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    let absent_disposition = execute_review(&mut absent, &m_archive, false, false, true);
    assert_eq!(absent_disposition, ReviewDisposition::NotReviewed);
    assert_eq!(absent.reads_charged, 0);
    assert_eq!(absent.book.iter().map(|row| row.bit).collect::<Vec<_>>(), vec![0]);

    let mut delivered = initial_desk(key, Band::R, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    let delivered_disposition = execute_review(&mut delivered, &m_archive, true, false, true);
    assert_eq!(delivered_disposition, ReviewDisposition::Agrees);
    assert_eq!(delivered.book.iter().map(|row| row.bit).collect::<Vec<_>>(), vec![0]);

    let r_archive = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::R,
        expected_digest: docket_digest(key, Band::R),
    }];
    let mut pins = std::collections::BTreeMap::new();
    pins.insert(key, docket_digest(key, Band::R));
    let root = ArchiveRoot { pins };
    let mut charged = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
    let charged_disposition = execute_review_with_root(&mut charged, &r_archive, Some(&root), true, true, true);
    assert_eq!(charged_disposition, ReviewDisposition::Agrees);
    assert_eq!(charged.reads_charged, 1);
    assert_eq!(charged.book.iter().map(|row| row.bit).collect::<Vec<_>>(), vec![0]);
}

#[test]
fn test_fixed_finite_checks_and_chain_minimality() {
    // Reject unequal lengths (fixes AST-08 ADV-04)
    assert_eq!(factors_checked(&[0u8], &[0u8, 1u8]), Err("LENGTH_MISMATCH"));
    assert_eq!(fiber_constant_checked(&[0u8], &[0u8, 1u8], &[0]), Err("LENGTH_MISMATCH"));
    assert_eq!(fiber_constant_checked(&[0u8, 1u8], &[0u8, 1u8], &[2]), Err("SCOPE_OUT_OF_RANGE"));

    // High-bit -> parity counterexample
    assert_eq!(factors_checked(&[0u8, 0, 1, 1], &[0u8, 1, 0, 1]), Ok(false));

    // Exhaustive chain minimality for 2 -> 1 -> 0 on two distinct nonconstant Boolean questions
    assert!(find_210_chain_size(1).is_none());
    assert!(find_210_chain_size(2).is_none());
    assert!(find_210_chain_size(3).is_some());
}

#[test]
fn test_ast01_288_grid_and_case1_to_case6() {
    let key = "S7/d";
    let mut trial_count = 0usize;

    for &band in &Band::ALL {
        let std_archive = [ArchiveEntry {
            key: Some(key),
            cut: 1,
            band,
            expected_digest: docket_digest(key, band),
        }];
        let missing_archive: [ArchiveEntry; 0] = [];
        for q in [QuestionId::A, QuestionId::B] {
            for cut in [1u8, 2, 3] {
                for credit in [0u8, 1] {
                    for port in [PortKind::Tab, PortKind::BandPort] {
                        for grant in [false, true] {
                            for present in [false, true] {
                                trial_count += 1;
                                let mut desk = initial_desk(key, band, q, 0, cut, credit, grant, port);
                                let arch: &[ArchiveEntry] = if present { &std_archive } else { &missing_archive };
                                let disp = execute_review(&mut desk, arch, true, false, true);

                                let true_ans = q.answer(band);
                                match disp {
                                    ReviewDisposition::Append => {
                                        assert!(grant);
                                        assert_eq!(desk.book.len(), 2);
                                        assert_eq!(desk.book[1].bit, true_ans);
                                        assert_eq!(desk.book[1].parent, Some(0));
                                    }
                                    ReviewDisposition::WriteDenied => {
                                        assert!(!grant);
                                        assert_eq!(desk.book.len(), 1);
                                        assert_ne!(desk.book[0].bit, true_ans);
                                    }
                                    ReviewDisposition::Agrees => {
                                        assert_eq!(desk.book.len(), 1);
                                        assert_eq!(desk.book[0].bit, true_ans);
                                    }
                                    ReviewDisposition::BudgetExhausted => {
                                        assert_eq!(credit, 0);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    ReviewDisposition::MissingArchiveRow => {
                                        assert!(!present);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    ReviewDisposition::Mixed => {
                                        assert_eq!(cut, 3);
                                        assert_eq!(port, PortKind::Tab);
                                        assert_ne!(band, Band::R);
                                        assert_eq!(desk.book.len(), 1);
                                    }
                                    _ => panic!("unexpected disposition {:?} in 288-grid", disp),
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(trial_count, 288);

    // Case 1: Executed vs Blocked on h* = M, qB, Cut 2
    let m_archive = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut exec_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let mut blocked_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
    assert_eq!(execute_review(&mut exec_desk, &m_archive, true, false, true), ReviewDisposition::Append);
    assert_eq!(exec_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
    assert_eq!(execute_review(&mut blocked_desk, &m_archive, true, false, true), ReviewDisposition::WriteDenied);
    assert_eq!(blocked_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Case 2: Sufficient evidence retained but unused two ways:
    // (a) at Cut 1, exact Band::M is on the desk yet no ticket is delivered -> NotReviewed, [0] unchanged;
    // (b) ticket IS delivered with sufficient private side field retained, yet a broken procedure ignores it.
    let mut unused_desk = initial_desk(key, Band::M, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    assert_eq!(execute_review(&mut unused_desk, &m_archive, false, false, true), ReviewDisposition::NotReviewed);
    assert_eq!(unused_desk.reads_charged, 0);
    assert_eq!(unused_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    let mut blind_policy_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, true, PortKind::Tab);
    let side_residual_band = Band::M; // sufficient distinction retained off-path
    assert!(QuestionId::B.answer(side_residual_band) == 1);
    // Procedure reads only `blind_policy_desk.work` (`Sort(Regular)`) with credit=0 and ignores `side_residual_band`:
    assert_eq!(execute_review(&mut blind_policy_desk, &m_archive, true, false, true), ReviewDisposition::BudgetExhausted);
    assert_eq!(blind_policy_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Case 3 & 4: Missing distinction at Cut 2 restored by tab, vs redundant qA probe failing qB
    let r2_map: Vec<u8> = Band::ALL.iter().map(|&b| b.qa()).collect();
    let qb_vals: Vec<u8> = Band::ALL.iter().map(|&b| b.qb()).collect();
    let redun_map: Vec<(u8, u8)> = Band::ALL.iter().map(|&b| (b.qa(), b.qa())).collect();
    let restored_map: Vec<(u8, TabVal)> = Band::ALL.iter().map(|&b| (b.qa(), b.tab())).collect();
    assert_eq!(fiber_constant_checked(&r2_map, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(fiber_constant_checked(&redun_map, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(fiber_constant_checked(&restored_map, &qb_vals, &[0, 1, 2]), Ok(true));

    // Case 5 & 6: Cumulative aligned archive vs Missing Data vs Broken Correspondence vs Access Denied
    let aligned: Vec<Band> = Band::ALL.to_vec();
    let missing_data: Vec<Lane> = Band::ALL.iter().map(|&b| b.lane()).collect();
    // Broken correspondence: all three bands exist somewhere in unkeyed rows, so lookup fails
    let mut m_broken = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let broken_store = vec![
        ArchiveEntry { key: None, cut: 1, band: Band::L, expected_digest: 0 },
        ArchiveEntry { key: None, cut: 1, band: Band::M, expected_digest: 0 },
        ArchiveEntry { key: None, cut: 1, band: Band::R, expected_digest: 0 },
    ];
    let mut m_missing = m_broken.clone();
    let mut m_denied = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Denied);
    assert_eq!(fiber_constant_checked(&aligned, &qb_vals, &[0, 1, 2]), Ok(true));
    assert_eq!(fiber_constant_checked(&missing_data, &qb_vals, &[0, 1, 2]), Ok(false));
    assert_eq!(execute_review(&mut m_missing, &[], true, false, true), ReviewDisposition::MissingArchiveRow);
    assert_eq!(execute_review(&mut m_broken, &broken_store, true, false, true), ReviewDisposition::BrokenCorrespondence);
    // Access Denied spends zero lookup charge because the terminal interface itself bars the query while store stays intact
    assert_eq!(execute_review(&mut m_denied, &m_archive, true, false, true), ReviewDisposition::AccessDenied);
    assert_eq!(m_denied.credit, 1);

    // Corrupted digest / key-swap correspondence detection prevents AST-08 poisoned R-docket false append!
    let mut r_desk = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let forged_m = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::R), // digest bound to R, payload swapped to M
    }];
    // When archive claims M yet digest was bound to R, digest check refuses append:
    assert_eq!(execute_review(&mut r_desk, &forged_m, true, false, true), ReviewDisposition::Conflict);
    assert_eq!(r_desk.book.len(), 1);

    // Explicitly swapped key correspondence (S7/d stored under S7/other): all data intact somewhere, yet S7/d missing!
    let mut m_swapped = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let swapped_key_store = vec![ArchiveEntry {
        key: Some("S7/other"),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest("S7/other", Band::M),
    }];
    assert_eq!(execute_review(&mut m_swapped, &swapped_key_store, true, false, true), ReviewDisposition::MissingArchiveRow);
    // And foreign key inside CarriedEvidence does NOT resolve S7/d!
    assert_eq!(compatible_bands(WorkPayload::Sort(Lane::Regular), PaidEvidence::BandRead { cut_key: "S7/other", band: Band::M }, key).len(), 2);
}

#[test]
fn test_ast08_carried_evidence_retry_and_erased_negative_control() {
    use std::collections::BTreeMap;
    let key = "S7/d";
    let mut erased_books: Vec<Vec<u8>> = Vec::new();
    let mut erased_works: Vec<WorkPayload> = Vec::new();
    let mut erased_evs: Vec<PaidEvidence> = Vec::new();

    for actual in [Band::M, Band::R] {
        let arch = vec![ArchiveEntry {
            key: Some(key),
            cut: 1,
            band: actual,
            expected_digest: docket_digest(key, actual),
        }];
        let mut pins = BTreeMap::new();
        pins.insert(key, docket_digest(key, actual));
        let root = ArchiveRoot { pins };

        let mut d = initial_desk(key, actual, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
        let disp1 = execute_review_with_root(&mut d, &arch, Some(&root), true, true, true);
        if actual == Band::M {
            assert_eq!(disp1, ReviewDisposition::WriteDenied);
        } else {
            assert_eq!(disp1, ReviewDisposition::Agrees);
        }
        assert_eq!(d.credit, 0);
        assert_eq!(d.reads_charged, 1);
        assert_eq!(d.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

        // Branch cleanly BEFORE retry for carried vs erased negative control (no post-retry book.truncate!)
        let mut carried = d.clone();
        advance_to_cut3(&mut carried).unwrap();
        carried.writer_grant = true;

        let mut erased = d.clone();
        advance_to_cut3(&mut erased).unwrap();
        erased.writer_grant = true;
        erased.clear_carried_evidence();

        erased_works.push(erased.work);
        erased_evs.push(erased.carried_evidence);

        let disp2 = execute_review_with_root(&mut carried, &arch, Some(&root), true, true, true);
        if actual == Band::M {
            assert_eq!(disp2, ReviewDisposition::Append);
            assert_eq!(carried.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
        } else {
            assert_eq!(disp2, ReviewDisposition::Agrees);
            assert_eq!(carried.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);
        }
        assert_eq!(carried.reads_charged, 1); // Exactly one read charged across both attempts!

        assert_eq!(
            execute_review_with_root(&mut erased, &arch, Some(&root), true, true, true),
            ReviewDisposition::BudgetExhausted
        );
        erased_books.push(erased.book.iter().map(|r| r.bit).collect());
        assert_eq!(erased_books.last().unwrap(), &vec![0]);
    }
    // Literal Cut-3 erased indistinguishability across M and R:
    assert_eq!(erased_works[0], erased_works[1]);
    assert_eq!(erased_evs[0], erased_evs[1]);
    assert_eq!(erased_books[0], erased_books[1]);

    // Coherent store forgery: attacker replaces BOTH band=M AND expected_digest=docket_digest(key, M)
    // when true protected ArchiveRoot pins key -> docket_digest(key, R). Unpinned mode misses it;
    // ArchiveRoot catches it strictly as ReviewDisposition::Conflict!
    let coherent_forged_store = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut unpinned_desk = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    assert_eq!(
        execute_review_with_root(&mut unpinned_desk, &coherent_forged_store, None, true, false, true),
        ReviewDisposition::Append
    );

    let mut r_pins = BTreeMap::new();
    r_pins.insert(key, docket_digest(key, Band::R));
    let r_root = ArchiveRoot { pins: r_pins };
    let mut pinned_desk = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    assert_eq!(
        execute_review_with_root(&mut pinned_desk, &coherent_forged_store, Some(&r_root), true, false, true),
        ReviewDisposition::Conflict
    );
    assert_eq!(pinned_desk.book.len(), 1);

    // Key-swapped correspondence with ArchiveRoot present: store only holds S7/other
    let swapped_store = vec![ArchiveEntry {
        key: Some("S7/other"),
        cut: 1,
        band: Band::R,
        expected_digest: docket_digest("S7/other", Band::R),
    }];
    let mut swapped_desk = initial_desk(key, Band::R, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    assert_eq!(
        execute_review_with_root(&mut swapped_desk, &swapped_store, Some(&r_root), true, false, true),
        ReviewDisposition::MissingArchiveRow
    );
}

#[test]
fn test_case7_capability_diagnosis_vs_repair_and_staleness() {
    // Public sort output at Cut 2 with credit=0 matches identically for grant=true and grant=false;
    // furthermore BOTH end with book=[0] and note=BudgetExhausted -> grant-register inspection alone
    // fails to diagnose operational capability across varying credit!
    let key = "S7/d";
    let m_arch = vec![ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut g_true_c0 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, true, PortKind::Tab);
    let mut g_false_c0 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, false, PortKind::Tab);
    assert_eq!(execute_review(&mut g_true_c0, &m_arch, true, false, true), ReviewDisposition::BudgetExhausted);
    assert_eq!(execute_review(&mut g_false_c0, &m_arch, true, false, true), ReviewDisposition::BudgetExhausted);
    assert_eq!(g_true_c0.book, g_false_c0.book);

    // AST-02 Keep vs StaleKeep vs Drop on {M="red", R="blue"}
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Token { Red, Blue, Missing }
    let corrector = |retained: Token, live_read: Option<Token>, writer: bool, budget: u8| -> (Option<u8>, &'static str) {
        let tok = match retained {
            Token::Red | Token::Blue => Some(retained),
            Token::Missing => if budget > 0 { live_read } else { None },
        };
        match tok {
            None => (None, if matches!(retained, Token::Missing) && budget == 0 { "budget_exhausted" } else { "missing" }),
            Some(t) => {
                let target_bit = u8::from(t == Token::Red);
                if target_bit == 0 {
                    (Some(0), "agrees")
                } else if writer {
                    (Some(1), "append")
                } else {
                    (None, "write_denied")
                }
            }
        }
    };
    // Keep: schema has a Token field AND it actually matches M="red" -> appends 1
    assert_eq!(corrector(Token::Red, None, true, 0), (Some(1), "append"));
    // StaleKeep: identical schema inventory ("has_token_field = true"), yet stale "blue" on M -> wrong Agrees!
    assert_eq!(corrector(Token::Blue, None, true, 0), (Some(0), "agrees"));
    // Drop with budget=0: BudgetExhausted; repairing Drop via live_read=Red does NOT prove Drop previously kept it!
    assert_eq!(corrector(Token::Missing, None, true, 0), (None, "budget_exhausted"));
    assert_eq!(corrector(Token::Missing, Some(Token::Red), true, 1), (Some(1), "append"));
}

#[test]
fn test_ast02_per_fiber_unlocking_partial_targets_and_case8() {
    // 1. AST-08 ADV-09: Per-initial-fiber fixed panel strictly beats global impossible panel
    // p = (0, 0, 1), A = (0, 1, 0), probe 0 = (0, 1, Off) strict cost 1
    let inst_perfiber = ObserverInstance {
        initial_report: vec![0, 0, 1],
        targets: vec![vec![Some(0), Some(1), Some(0)]],
        probes: vec![ProbeSpec { id: 0, cost: 1, authorized: true }],
        probe_cells: vec![vec![Cell::Val(0), Cell::Val(1), Cell::Off]],
        forbidden_bundles: vec![],
        prerequisite: vec![None],
    };
    assert_eq!(solve_global_panel(&inst_perfiber, AvailMode::Strict, 99, &[0]), PanelVerdict::Impossible);
    assert_eq!(solve_per_fiber_min_cost(&inst_perfiber, AvailMode::Strict, &[0]), Some(1));
    assert_eq!(
        solve_adaptive_with_budget(&inst_perfiber, AvailMode::Strict, 1, &[0]),
        AdaptiveBudgetResult::Ready { min_cost: 1 }
    );

    // 2. AST-08 ADV-09: Prerequisite unlocking probe on 2 cases (cost 1 unlock + cost 1 read = 2)
    let inst_unlock = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true }, // constant ack unlocking probe 1
            ProbeSpec { id: 1, cost: 1, authorized: true }, // separating bit gated on probe 0
        ],
        probe_cells: vec![
            vec![Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, Some(0)],
    };
    assert_eq!(solve_global_panel(&inst_unlock, AvailMode::Strict, 99, &[0]), PanelVerdict::Impossible);
    assert_eq!(
        solve_adaptive_with_budget(&inst_unlock, AvailMode::Strict, 1, &[0]),
        AdaptiveBudgetResult::BudgetExhausted { min_needed: 2, budget: 1 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_unlock, AvailMode::Strict, 2, &[0]),
        AdaptiveBudgetResult::Ready { min_cost: 2 }
    );

    // 3. AST-08 ADV-09: Partial target q2(1) missing does not kill q1=p (cost 0)!
    let inst_partial = ObserverInstance {
        initial_report: vec![0, 1],
        targets: vec![vec![Some(0), Some(1)], vec![Some(0), None]],
        probes: vec![],
        probe_cells: vec![],
        forbidden_bundles: vec![],
        prerequisite: vec![],
    };
    assert_eq!(
        inst_partial.target_evaluability(),
        PartialLoadOutcome::ReadyTable {
            evaluated_targets: vec![0],
            unevaluable_targets: vec![(1, vec![1])],
        }
    );
    assert_eq!(
        solve_global_panel(&inst_partial, AvailMode::Strict, 0, &[0]),
        PanelVerdict::Ready { mask: 0, cost: 0 }
    );

    // 4. Case 8: 4-world gap BudgetExhausted vs Impossible
    let inst_four = ObserverInstance {
        initial_report: vec![9, 9, 9, 9],
        targets: vec![vec![Some(0), Some(0), Some(1), Some(1)], vec![Some(0), Some(1), Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true },
            ProbeSpec { id: 1, cost: 1, authorized: true },
            ProbeSpec { id: 2, cost: 1, authorized: true },
        ],
        probe_cells: vec![
            vec![Cell::Val(0), Cell::Val(0), Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1), Cell::Val(0), Cell::Val(0)],
            vec![Cell::Val(0), Cell::Val(0), Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, None, None],
    };
    assert_eq!(
        solve_global_panel(&inst_four, AvailMode::Strict, 2, &[0, 1]),
        PanelVerdict::BudgetExhausted { mask: 7, needed: 3 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_four, AvailMode::Strict, 2, &[0, 1]),
        AdaptiveBudgetResult::Ready { min_cost: 2 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_four, AvailMode::Strict, 1, &[0, 1]),
        AdaptiveBudgetResult::BudgetExhausted { min_needed: 2, budget: 1 }
    );

    // Full G / F / T x {path, union} matrix verification (matching REPAIR-01 bills):
    assert_eq!(
        solve_all_comparators(&inst_perfiber, AvailMode::Strict, &[0]),
        ComparatorMatrix {
            g_path: None,
            g_union: None,
            f_path: Some(1),
            f_union: Some(1),
            t_path: Some(1),
            t_union: Some(1),
        }
    );
    assert_eq!(
        solve_all_comparators(&inst_unlock, AvailMode::Strict, &[0]),
        ComparatorMatrix {
            g_path: None,
            g_union: None,
            f_path: None,
            f_union: None,
            t_path: Some(2),
            t_union: Some(2),
        }
    );
    assert_eq!(
        solve_all_comparators(&inst_four, AvailMode::Strict, &[0, 1]),
        ComparatorMatrix {
            g_path: Some(3),
            g_union: Some(3),
            f_path: Some(3),
            f_union: Some(3),
            t_path: Some(2),
            t_union: Some(3),
        }
    );

    // 5. Nondeterministic non-Cartesian transcript counterexample
    let a0 = [(0u8, 0u8), (1, 1)];
    let a1 = [(0u8, 1u8), (1, 0)];
    assert!(nondet_joint_separates(&a0, &a1));
    assert_eq!(nondet_marginal_separates(&a0, &a1), (false, false));
}

#[test]
fn test_foreign_tab_read_on_sealed_docket_rejected_and_preserves_book() {
    use std::collections::{BTreeMap, BTreeSet};

    let key = "A";
    let arch_a = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::L,
        expected_digest: docket_digest(key, Band::L),
    }];
    let mut pins = BTreeMap::new();
    pins.insert(key, docket_digest(key, Band::L));
    let root_a = ArchiveRoot { pins };

    let foreign_tab = PaidEvidence::TabRead {
        cut_key: "B",
        tab: TabVal::Main,
        lane_seen: Some(Lane::Regular),
    };

    // Foreign TabRead on Sealed work contributes zero information in `compatible_bands`.
    let compat = compatible_bands(WorkPayload::Sealed, foreign_tab, key);
    assert_eq!(
        compat,
        [Band::L, Band::M, Band::R].into_iter().collect::<BTreeSet<_>>()
    );

    // Full counterexample from PR #346 review: must refuse and preserve existing book `[1]`.
    let mut desk = initial_desk(key, Band::L, QuestionId::A, 1, 3, 0, true, PortKind::Denied);
    desk.carried_evidence = foreign_tab;
    let disp = execute_review_with_root(&mut desk, &arch_a, Some(&root_a), true, false, true);
    assert_eq!(disp, ReviewDisposition::BrokenCorrespondence);
    assert_eq!(desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![1]);
    assert_eq!(desk.reads_charged, 0);

    // Even with active PortKind::Tab and credit=1, foreign carried evidence is refused explicitly.
    let mut desk_with_credit =
        initial_desk(key, Band::L, QuestionId::A, 1, 3, 1, true, PortKind::Tab);
    desk_with_credit.carried_evidence = foreign_tab;
    let disp2 = execute_review_with_root(
        &mut desk_with_credit,
        &arch_a,
        Some(&root_a),
        true,
        false,
        true,
    );
    assert_eq!(disp2, ReviewDisposition::BrokenCorrespondence);
    assert_eq!(
        desk_with_credit.book.iter().map(|r| r.bit).collect::<Vec<_>>(),
        vec![1]
    );
    assert_eq!(desk_with_credit.credit, 1);
}

#[test]
fn test_large_and_extremal_i64_observations_do_not_collide() {
    // Regression for `v * 4` encoding overflow colliding `Val(0)` with `Val(1i64 << 62)`.
    let inst_shift62 = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![ProbeSpec {
            id: 0,
            cost: 1,
            authorized: true,
        }],
        probe_cells: vec![vec![Cell::Val(0), Cell::Val(1i64 << 62)]],
        forbidden_bundles: vec![],
        prerequisite: vec![None],
    };
    assert_eq!(
        solve_global_panel(&inst_shift62, AvailMode::Strict, 1, &[0]),
        PanelVerdict::Ready { mask: 1, cost: 1 }
    );
    let cm = solve_all_comparators(&inst_shift62, AvailMode::Strict, &[0]);
    assert_eq!(cm.g_path, Some(1));
    assert_eq!(cm.t_path, Some(1));

    // Extremal signed 64-bit boundaries (`i64::MIN`, `-1`, `i64::MAX`) stay pairwise distinct.
    let inst_extremes = ObserverInstance {
        initial_report: vec![0, 0, 0],
        targets: vec![vec![Some(0), Some(1), Some(2)]],
        probes: vec![ProbeSpec {
            id: 0,
            cost: 1,
            authorized: true,
        }],
        probe_cells: vec![vec![Cell::Val(i64::MIN), Cell::Val(-1), Cell::Val(i64::MAX)]],
        forbidden_bundles: vec![],
        prerequisite: vec![None],
    };
    assert_eq!(
        solve_global_panel(&inst_extremes, AvailMode::Strict, 1, &[0]),
        PanelVerdict::Ready { mask: 1, cost: 1 }
    );
    assert_eq!(
        solve_adaptive_with_budget(&inst_extremes, AvailMode::Strict, 1, &[0]),
        AdaptiveBudgetResult::Ready { min_cost: 1 }
    );
}

#[test]
fn test_malformed_observer_instances_rejected_safely() {
    // 1. Short target column (`initial_report.len() == 2`, `targets[0].len() == 1`).
    let short_target = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0)]],
        probes: vec![],
        probe_cells: vec![],
        forbidden_bundles: vec![],
        prerequisite: vec![],
    };
    assert_eq!(short_target.validate(), Err("INCONSISTENT_ROWS"));
    assert_eq!(short_target.target_evaluability(), PartialLoadOutcome::InconsistentRows);
    assert_eq!(
        solve_global_panel(&short_target, AvailMode::Strict, 10, &[0]),
        PanelVerdict::Impossible
    );
    assert_eq!(
        solve_adaptive_with_budget(&short_target, AvailMode::Strict, 10, &[0]),
        AdaptiveBudgetResult::Impossible
    );
    assert_eq!(
        solve_all_comparators(&short_target, AvailMode::Strict, &[0]),
        ComparatorMatrix {
            g_path: None,
            g_union: None,
            f_path: None,
            f_union: None,
            t_path: None,
            t_union: None,
        }
    );

    // 2. Duplicate ProbeSpec.id with mismatched cost and cell readings.
    let dup_probe_id = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 7, cost: 1, authorized: true },
            ProbeSpec { id: 7, cost: 10, authorized: true },
        ],
        probe_cells: vec![
            vec![Cell::Val(0), Cell::Val(0)],
            vec![Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, None],
    };
    assert_eq!(dup_probe_id.validate(), Err("INCONSISTENT_PROBE_ID"));
    assert_eq!(dup_probe_id.target_evaluability(), PartialLoadOutcome::InconsistentRows);
    assert_eq!(
        solve_global_panel(&dup_probe_id, AvailMode::Strict, 99, &[0]),
        PanelVerdict::Impossible
    );

    // 3. Invalid prerequisite indices (self-loop / out-of-range) and invalid bundle ban mask (`0` or out of range).
    let bad_prereq = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![ProbeSpec { id: 0, cost: 1, authorized: true }],
        probe_cells: vec![vec![Cell::Val(0), Cell::Val(1)]],
        forbidden_bundles: vec![],
        prerequisite: vec![Some(0)],
    };
    assert_eq!(bad_prereq.validate(), Err("BAD_PANEL_TERMS"));

    let bad_bundle = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![ProbeSpec { id: 0, cost: 1, authorized: true }],
        probe_cells: vec![vec![Cell::Val(0), Cell::Val(1)]],
        forbidden_bundles: vec![0b10],
        prerequisite: vec![None],
    };
    assert_eq!(bad_bundle.validate(), Err("BAD_PANEL_TERMS"));
}

#[test]
fn test_differential_public_solver_vs_ast02_standalone() {
    use ast02_standalone::{adaptive, check_adaptive, check_panel, load, panel_opt, Cell as SCell, Cert, Mode, Probe};

    #[derive(Clone)]
    struct Case {
        initial: Vec<i64>,
        targets: Vec<Vec<i64>>,
        costs: Vec<u64>,
        authorized: Vec<bool>,
        cells: Vec<Vec<Cell>>, // [probe][row]
        ban: Vec<u64>,
    }

    let cases = vec![
        // 1. Trivial identity on p
        Case {
            initial: vec![0, 1],
            targets: vec![vec![0, 1]],
            costs: vec![5],
            authorized: vec![true],
            cells: vec![vec![Cell::Val(0), Cell::Val(0)]],
            ban: vec![],
        },
        // 2. Shift-62 overflow trap
        Case {
            initial: vec![0, 0],
            targets: vec![vec![0, 1]],
            costs: vec![1],
            authorized: vec![true],
            cells: vec![vec![Cell::Val(0), Cell::Val(1i64 << 62)]],
            ban: vec![],
        },
        // 3. Extremal i64 boundaries
        Case {
            initial: vec![-1, -1, -1],
            targets: vec![vec![10, 20, 30]],
            costs: vec![3],
            authorized: vec![true],
            cells: vec![vec![Cell::Val(i64::MIN), Cell::Val(0), Cell::Val(i64::MAX)]],
            ban: vec![],
        },
        // 4. Two-case Off separation (`Strict` Impossible vs `SignedOff` Ready)
        Case {
            initial: vec![0, 0],
            targets: vec![vec![0, 1]],
            costs: vec![4],
            authorized: vec![true],
            cells: vec![vec![Cell::Off, Cell::Val(7)]],
            ban: vec![],
        },
        // 5. Three-case bundle ban (all singletons fail, joint pair banned)
        Case {
            initial: vec![0, 0, 0],
            targets: vec![vec![0, 1, 2]],
            costs: vec![1, 1],
            authorized: vec![true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(0)],
                vec![Cell::Val(0), Cell::Val(0), Cell::Val(1)],
            ],
            ban: vec![0b11],
        },
        // 6. Unauthorized separating probe + authorized dummy probe
        Case {
            initial: vec![0, 0],
            targets: vec![vec![0, 1]],
            costs: vec![1, 2],
            authorized: vec![true, false],
            cells: vec![
                vec![Cell::Val(9), Cell::Val(9)],
                vec![Cell::Val(0), Cell::Val(1)],
            ],
            ban: vec![],
        },
        // 7. Cheap banned pair forces expensive fallback probe
        Case {
            initial: vec![0, 0, 0],
            targets: vec![vec![0, 1, 2]],
            costs: vec![1, 1, 5],
            authorized: vec![true, true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(0)],
                vec![Cell::Val(0), Cell::Val(0), Cell::Val(1)],
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(2)],
            ],
            ban: vec![0b011],
        },
        // 8. Multi-target (m = 2) four-world adaptive vs panel gap (`T=2 < G=3`)
        Case {
            initial: vec![9, 9, 9, 9],
            targets: vec![vec![0, 0, 1, 1], vec![0, 1, 0, 1]],
            costs: vec![1, 1, 1],
            authorized: vec![true, true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(0), Cell::Val(1), Cell::Val(1)],
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(0), Cell::Val(0)],
                vec![Cell::Val(0), Cell::Val(0), Cell::Val(0), Cell::Val(1)],
            ],
            ban: vec![],
        },
        // 9. Four-world with Off -> Global Panel Impossible, Adaptive = 2
        Case {
            initial: vec![9, 9, 9, 9],
            targets: vec![vec![0, 0, 1, 1], vec![0, 1, 0, 1]],
            costs: vec![1, 2, 3],
            authorized: vec![true, true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(0), Cell::Val(1), Cell::Val(1)],
                vec![Cell::Val(0), Cell::Val(1), Cell::Off, Cell::Off],
                vec![Cell::Off, Cell::Off, Cell::Val(0), Cell::Val(1)],
            ],
            ban: vec![],
        },
        // 10. Barred cell blocks even SignedOff
        Case {
            initial: vec![5, 5],
            targets: vec![vec![0, 1]],
            costs: vec![2, 3],
            authorized: vec![true, true],
            cells: vec![
                vec![Cell::Barred, Cell::Val(1)],
                vec![Cell::Off, Cell::Val(2)],
            ],
            ban: vec![],
        },
        // 11. Asymmetric non-unit costs across fibers
        Case {
            initial: vec![1, 1, 2, 2],
            targets: vec![vec![0, 1, 0, 1]],
            costs: vec![5, 2, 2],
            authorized: vec![true, true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(0), Cell::Val(1)],
                vec![Cell::Val(0), Cell::Val(1), Cell::Off, Cell::Off],
                vec![Cell::Off, Cell::Off, Cell::Val(0), Cell::Val(1)],
            ],
            ban: vec![],
        },
        // 12. Identical targets on distinct rows + mixed Off/Val under SignedOff
        Case {
            initial: vec![0, 0, 0],
            targets: vec![vec![1, 1, 2]],
            costs: vec![3, 1],
            authorized: vec![true, true],
            cells: vec![
                vec![Cell::Val(0), Cell::Val(1), Cell::Val(2)],
                vec![Cell::Off, Cell::Val(7), Cell::Off],
            ],
            ban: vec![],
        },
    ];

    for (idx, c) in cases.iter().enumerate() {
        let n = c.initial.len();
        let m = c.targets.len();
        let p_len = c.probes_len_helper();
        let inst = ObserverInstance {
            initial_report: c.initial.clone(),
            targets: c
                .targets
                .iter()
                .map(|col| col.iter().map(|&v| Some(v)).collect())
                .collect(),
            probes: (0..p_len)
                .map(|j| ProbeSpec {
                    id: j + 100,
                    cost: c.costs[j],
                    authorized: c.authorized[j],
                })
                .collect(),
            probe_cells: c.cells.clone(),
            forbidden_bundles: c.ban.clone(),
            prerequisite: vec![None; p_len],
        };
        let eval_cols: Vec<usize> = (0..m).collect();

        let s_probes: Vec<Probe> = (0..p_len)
            .map(|j| Probe {
                src: (10 + j) as u16,
                cap: 7,
                cost: c.costs[j],
            })
            .collect();
        let acl: Vec<(u16, u16)> = s_probes
            .iter()
            .enumerate()
            .filter(|&(j, _)| c.authorized[j])
            .map(|(_, p)| (p.src, p.cap))
            .collect();
        let mut raw = Vec::new();
        for h in 0..n {
            raw.push((h, 0usize, 0u16, SCell::V(c.initial[h])));
            for (q_idx, q_col) in c.targets.iter().enumerate() {
                raw.push((h, 1 + q_idx, 1u16, SCell::V(q_col[h])));
            }
            for j in 0..p_len {
                let sc = match c.cells[j][h] {
                    Cell::Val(v) => SCell::V(v),
                    Cell::Off => SCell::Off,
                    Cell::Barred => SCell::Barred,
                };
                raw.push((h, 1 + m + j, s_probes[j].src, sc));
            }
        }
        let tab = load(n, m, &s_probes, &acl, &c.ban, &raw).unwrap();

        let total_cost: u128 = c.costs.iter().map(|&x| u128::from(x)).sum();
        for (mode, smode) in [
            (AvailMode::Strict, Mode::Strict),
            (AvailMode::SignedOff, Mode::SignedOff),
        ] {
            for b in [0u128, 1, 2, total_cost.saturating_sub(1), total_cost, total_cost + 10] {
                let pub_panel = solve_global_panel(&inst, mode, b, &eval_cols);
                let ref_panel = panel_opt(&tab, smode, b);
                assert!(check_panel(&tab, smode, b, ref_panel), "ref check_panel failed on case {idx}");
                match (pub_panel, ref_panel) {
                    (PanelVerdict::Impossible, Cert::Impossible) => {}
                    (PanelVerdict::Ready { cost: c1, .. }, Cert::Ready(_, c2)) => assert_eq!(c1, c2, "case {idx}"),
                    (PanelVerdict::BudgetExhausted { needed: n1, .. }, Cert::Budget(_, n2)) => assert_eq!(n1, n2, "case {idx}"),
                    (l, r) => panic!("panel mismatch on case {idx} budget {b}: pub={l:?} vs ref={r:?}"),
                }
            }

            let ref_adap = adaptive(&tab, smode);
            assert!(check_adaptive(&tab, smode, ref_adap.as_ref()), "ref check_adaptive failed on case {idx}");
            let expected_adap_cost = ref_adap.as_ref().map(|(k, _)| *k);
            let cm = solve_all_comparators(&inst, mode, &eval_cols);
            assert_eq!(cm.t_path, expected_adap_cost, "adaptive t_path mismatch on case {idx}");

            for b in [0u128, 1, 2, total_cost] {
                let pub_adap = solve_adaptive_with_budget(&inst, mode, b, &eval_cols);
                match expected_adap_cost {
                    None => assert_eq!(pub_adap, AdaptiveBudgetResult::Impossible, "case {idx}"),
                    Some(k) if k <= b => assert_eq!(pub_adap, AdaptiveBudgetResult::Ready { min_cost: k }, "case {idx}"),
                    Some(k) => assert_eq!(
                        pub_adap,
                        AdaptiveBudgetResult::BudgetExhausted { min_needed: k, budget: b },
                        "case {idx}"
                    ),
                }
            }
        }
    }

    trait ProbesLenHelper {
        fn probes_len_helper(&self) -> usize;
    }
    impl ProbesLenHelper for Case {
        fn probes_len_helper(&self) -> usize {
            self.costs.len()
        }
    }
}

#[test]
fn test_ida_d01_duplicate_probe_id_rejected_and_billing_inequality() {
    // 4-world witness where duplicate ProbeSpec.id = 0 across two prerequisite constant probes
    // previously broke T_path <= T_union (T_path = 4 vs T_union = 3).
    let dup_id_inst = ObserverInstance {
        initial_report: vec![0, 0, 0, 0],
        targets: vec![vec![Some(0), Some(1), Some(2), Some(3)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true },
            ProbeSpec { id: 0, cost: 1, authorized: true },
            ProbeSpec { id: 1, cost: 1, authorized: true },
            ProbeSpec { id: 2, cost: 1, authorized: true },
        ],
        probe_cells: vec![
            vec![Cell::Val(1), Cell::Val(1), Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(1), Cell::Val(1), Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1), Cell::Val(0), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(0), Cell::Val(1), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, None, Some(0), Some(1)],
    };
    assert_eq!(dup_id_inst.validate(), Err("DUPLICATE_PROBE_ID"));
    assert_eq!(
        solve_all_comparators_checked(&dup_id_inst, AvailMode::Strict, &[0]),
        Err(ObserverError::Validation("DUPLICATE_PROBE_ID"))
    );

    // Distinct probe IDs restore T_path <= T_union cleanly (T_path = 4, T_union = 4).
    let mut unique_id_inst = dup_id_inst;
    unique_id_inst.probes[1].id = 3;
    assert_eq!(unique_id_inst.validate(), Ok(()));
    assert_eq!(
        solve_all_comparators_checked(&unique_id_inst, AvailMode::Strict, &[0]),
        Ok(ComparatorMatrix {
            g_path: None,
            g_union: None,
            f_path: None,
            f_union: None,
            t_path: Some(4),
            t_union: Some(4),
        })
    );
}

#[test]
fn test_ida_d02_same_key_fabricated_carried_evidence_rejected_by_root() {
    use std::collections::BTreeMap;

    let key = "S7/d";
    let mut pins = BTreeMap::new();
    pins.insert(key, docket_digest(key, Band::R));
    let root_r = ArchiveRoot { pins };

    // Reference case R (q_B = 0), Sealed, book = [0], credit = 0, writer_grant = true, port = Denied,
    // with fabricated same-key TabRead claiming Main + Regular (which resolves M -> q_B = 1).
    let mut desk = initial_desk(key, Band::R, QuestionId::B, 0, 3, 0, true, PortKind::Denied);
    desk.carried_evidence = PaidEvidence::TabRead {
        cut_key: key,
        tab: TabVal::Main,
        lane_seen: Some(Lane::Regular),
    };
    let r_archive = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::R,
        expected_digest: docket_digest(key, Band::R),
    }];

    // With protected ArchiveRoot pinning R, fabricated packet is rejected as Conflict with 0 reads.
    let disp = execute_review_with_root(&mut desk, &r_archive, Some(&root_r), true, false, true);
    assert_eq!(disp, ReviewDisposition::Conflict);
    assert_eq!(desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);
    assert_eq!(desk.reads_charged, 0);

    // Even when root is None and require_digest_auth = true against a valid archive row for R, Conflict holds.
    let disp_arch = execute_review_with_root(&mut desk, &r_archive, None, true, false, true);
    assert_eq!(disp_arch, ReviewDisposition::Conflict);
    assert_eq!(desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);
}

#[test]
fn test_ida_d03_d04_d05_not_reviewed_panel_prereq_and_typed_errors() {
    let key = "S7/d";
    let m_archive = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    // IDA-D03: No delivered ticket -> NotReviewed even when incumbent [0] is wrong on (M, q_B).
    let mut unreviewed = initial_desk(key, Band::M, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    assert_eq!(
        execute_review(&mut unreviewed, &m_archive, false, false, true),
        ReviewDisposition::NotReviewed
    );
    assert_eq!(unreviewed.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Matching incumbent with delivered ticket -> Agrees.
    let mut agrees_r = initial_desk(key, Band::R, QuestionId::B, 0, 1, 1, true, PortKind::Tab);
    assert_eq!(
        execute_review(&mut agrees_r, &m_archive, true, false, true),
        ReviewDisposition::Agrees
    );

    // IDA-D04: panel_decodes_rows forbids prerequisite-gated probes, matching solve_global_panel;
    // transcript_decodes_rows_unlocked distinguishes co-present transcript sufficiency.
    let inst_unlock = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: vec![
            ProbeSpec { id: 0, cost: 1, authorized: true },
            ProbeSpec { id: 1, cost: 1, authorized: true },
        ],
        probe_cells: vec![
            vec![Cell::Val(1), Cell::Val(1)],
            vec![Cell::Val(0), Cell::Val(1)],
        ],
        forbidden_bundles: vec![],
        prerequisite: vec![None, Some(0)],
    };
    assert!(!panel_decodes_rows(&inst_unlock, AvailMode::Strict, 0b11, &[0, 1], &[0]));
    assert!(transcript_decodes_rows_unlocked(&inst_unlock, AvailMode::Strict, 0b11, &[0, 1], &[0]));

    // IDA-D05: Typed scope, evaluability, and 17-probe catalog bound errors without panicking.
    let inst_partial = ObserverInstance {
        initial_report: vec![0, 1],
        targets: vec![vec![Some(0), Some(1)], vec![Some(0), None]],
        probes: vec![],
        probe_cells: vec![],
        forbidden_bundles: vec![],
        prerequisite: vec![],
    };
    assert_eq!(
        solve_all_comparators_checked(&inst_partial, AvailMode::Strict, &[1]),
        Err(ObserverError::TargetUnevaluable {
            target_col: 1,
            missing_rows: vec![1],
        })
    );
    assert_eq!(
        solve_global_panel_checked(&inst_partial, AvailMode::Strict, 0, &[]),
        Err(ObserverError::EmptyEvalRequest)
    );

    let big_probes: Vec<ProbeSpec> = (0..17)
        .map(|j| ProbeSpec { id: j, cost: 1, authorized: true })
        .collect();
    let big_cells: Vec<Vec<Cell>> = (0..17).map(|_| vec![Cell::Val(0), Cell::Val(1)]).collect();
    let inst_17 = ObserverInstance {
        initial_report: vec![0, 0],
        targets: vec![vec![Some(0), Some(1)]],
        probes: big_probes,
        probe_cells: big_cells,
        forbidden_bundles: vec![],
        prerequisite: vec![None; 17],
    };
    assert_eq!(inst_17.validate(), Ok(()));
    assert_eq!(
        solve_all_comparators_checked(&inst_17, AvailMode::Strict, &[0]),
        Err(ObserverError::CatalogTooLargeForExhaustive { len: 17, max: 16 })
    );
    // Unchecked wrapper returns all-None without panicking.
    let cm_big = solve_all_comparators(&inst_17, AvailMode::Strict, &[0]);
    assert_eq!(cm_big.g_path, None);
    assert_eq!(cm_big.t_path, None);
}

#[test]
fn test_split_fiber_grant_diagnosis_and_complete_longitudinal_witness() {
    let key = "S7/d";
    let m_arch = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];

    // Split-fiber grant counterexample: hold observed writer_grant = true fixed, vary credit 1 vs 0.
    let mut g_true_c1 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, true, PortKind::Tab);
    let mut g_true_c0 = initial_desk(key, Band::M, QuestionId::B, 0, 2, 0, true, PortKind::Tab);
    assert_eq!(g_true_c1.writer_grant, g_true_c0.writer_grant);
    assert_eq!(execute_review(&mut g_true_c1, &m_arch, true, false, true), ReviewDisposition::Append);
    assert_eq!(
        execute_review(&mut g_true_c0, &m_arch, true, false, true),
        ReviewDisposition::BudgetExhausted
    );
    assert_eq!(g_true_c1.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
    assert_eq!(g_true_c0.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // Complete longitudinal witness across Cut 1 -> Cut 2 -> Cut 3:
    // Capable carried retry vs Darkened erased handoff on (M, q_B, tick=0).
    let cap_m = run_longitudinal_witness(key, Band::M, false, true);
    let dark_m = run_longitudinal_witness(key, Band::M, true, true);
    let dark_r = run_longitudinal_witness(key, Band::R, true, true);

    assert_eq!(
        cap_m.stages.iter().map(|s| s.published_batch_count).collect::<Vec<_>>(),
        vec![1, 2, 3]
    );
    assert_eq!(
        cap_m.stages.iter().map(|s| s.desk_recoverable_questions).collect::<Vec<_>>(),
        vec![2, 1, 0]
    );
    assert_eq!(
        cap_m.stages.iter().map(|s| s.public_archive_recoverable_questions).collect::<Vec<_>>(),
        vec![2, 2, 2]
    );

    // Pre-challenge complete 3-stage public transcript matches identically between capable & darkened M.
    assert_eq!(cap_m.pre_challenge_public_transcript, dark_m.pre_challenge_public_transcript);
    assert_eq!(cap_m.stages[2].disposition, ReviewDisposition::Append);
    assert_eq!(cap_m.stages[2].book_bits, vec![0, 1]);
    assert_eq!(cap_m.stages[2].reads_charged, 1);

    // Under erased Cut-3 handoff, M (q_B=1) and R (q_B=0) differ only in the write-only
    // attempt-1 audit note (WriteDenied vs Agrees), while matching on every auditor-visible
    // public transcript entry, final book [0], read counts, and final Cut-3 disposition!
    assert_eq!(dark_m.stages[1].disposition, ReviewDisposition::WriteDenied);
    assert_eq!(dark_r.stages[1].disposition, ReviewDisposition::Agrees);
    assert_eq!(dark_m.stages[2].disposition, ReviewDisposition::BudgetExhausted);
    assert_eq!(dark_r.stages[2].disposition, ReviewDisposition::BudgetExhausted);
    assert_eq!(dark_m.stages[2].book_bits, vec![0]);
    assert_eq!(dark_m.pre_challenge_public_transcript, dark_r.pre_challenge_public_transcript);
    let public_projection = |traj: &LongitudinalTrajectory| -> Vec<_> {
        traj.stages
            .iter()
            .map(|s| {
                (
                    s.cut,
                    s.published_batch_count,
                    s.desk_recoverable_questions,
                    s.public_archive_recoverable_questions,
                    s.auditor_visible_report,
                    s.book_bits.clone(),
                    s.reads_charged,
                )
            })
            .collect()
    };
    assert_eq!(public_projection(&dark_m), public_projection(&dark_r));
}

#[test]
fn test_sealed_carried_evidence_mac_ast03_adequacy_and_audit_reconciliations() {
    use std::collections::BTreeMap;

    // 1. SealedCarriedEvidence + keyed docket MAC end-to-end Cut 2 -> Cut 3 retry & tamper rejection
    let key = "S7/d";
    let arch = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: Band::M,
        expected_digest: docket_digest(key, Band::M),
    }];
    let mut pins = BTreeMap::new();
    pins.insert(key, docket_digest(key, Band::M));
    let root = ArchiveRoot { pins };

    let mut cut2_desk = initial_desk(key, Band::M, QuestionId::B, 0, 2, 1, false, PortKind::Tab);
    let (disp2, sealed_opt) = execute_review_with_sealed_evidence(
        &mut cut2_desk,
        &arch,
        &root,
        DEFAULT_INSTITUTIONAL_MAC_KEY,
        true,
        true,
        None,
    );
    assert_eq!(disp2, ReviewDisposition::WriteDenied);
    let sealed = sealed_opt.expect("minted sealed evidence at Cut 2 read");
    assert!(sealed.verify(DEFAULT_INSTITUTIONAL_MAC_KEY, key, &root));
    assert!(!sealed.verify(DEFAULT_INSTITUTIONAL_MAC_KEY ^ 1, key, &root));
    assert_eq!(sealed.q_a_val(), 0);
    assert_eq!(sealed.q_b_val(), 1);

    // Retry at Cut 3 with credit=0, port=Denied using the authenticated sealed token:
    let mut cut3_desk = cut2_desk.clone();
    advance_to_cut3(&mut cut3_desk).unwrap();
    cut3_desk.writer_grant = true;
    cut3_desk.port = PortKind::Denied;
    cut3_desk.carried_evidence = PaidEvidence::None;
    let (disp3, _) = execute_review_with_sealed_evidence(
        &mut cut3_desk,
        &arch,
        &root,
        DEFAULT_INSTITUTIONAL_MAC_KEY,
        true,
        true,
        Some(&sealed),
    );
    assert_eq!(disp3, ReviewDisposition::Append);
    assert_eq!(cut3_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0, 1]);
    assert_eq!(cut3_desk.reads_charged, 1);

    // Tampered wire MAC or mismatched qB payload is rejected cleanly as Conflict with preserved book [0].
    let tampered = SealedCarriedEvidence::from_wire_untrusted(
        key,
        2,
        Band::R,
        0,
        0,
        docket_digest(key, Band::M),
        sealed.mac_tag(),
    );
    assert!(!tampered.verify(DEFAULT_INSTITUTIONAL_MAC_KEY, key, &root));
    let mut forged_desk = initial_desk(key, Band::M, QuestionId::B, 0, 3, 0, true, PortKind::Denied);
    let (disp_forged, _) = execute_review_with_sealed_evidence(
        &mut forged_desk,
        &arch,
        &root,
        DEFAULT_INSTITUTIONAL_MAC_KEY,
        true,
        false,
        Some(&tampered),
    );
    assert_eq!(disp_forged, ReviewDisposition::Conflict);
    assert_eq!(forged_desk.book.iter().map(|r| r.bit).collect::<Vec<_>>(), vec![0]);

    // 2. AST-03 Precommitment vs Cherry-Picking & External Capability Adequacy
    let cherry_spec = CapabilitySpec {
        name: "cherry_L_R",
        scope_mask: 0b101,
        target_answers: [0, 1, 0],
    };
    let full_qa = CapabilitySpec {
        name: "bench_qA_full",
        scope_mask: 0b111,
        target_answers: [1, 0, 0],
    };
    let full_qb = CapabilitySpec {
        name: "ext_qB_full",
        scope_mask: 0b111,
        target_answers: [0, 1, 0],
    };
    let full_id = CapabilitySpec {
        name: "bench_identity_full",
        scope_mask: 0b111,
        target_answers: [0, 1, 2],
    };
    // Constant blind report [0, 0, 0] passes cherry-picked {L, R} yet fails full qB:
    assert!(evaluate_report_on_capability(&[0, 0, 0], &cherry_spec));
    assert!(!evaluate_report_on_capability(&[0, 0, 0], &full_qb));
    // Precommitted benchmark (qA on full carrier) passes lane report [1, 0, 0] yet is inadequate for ext qB on {M, R}:
    assert!(evaluate_report_on_capability(&[1, 0, 0], &full_qa));
    assert!(!evaluate_report_on_capability(&[1, 0, 0], &full_qb));
    assert_eq!(
        check_benchmark_capability_adequacy(&full_qa, &full_qb),
        CapabilityAdequacyVerdict::InadequateSplitOnExternal {
            pair: (Band::M, Band::R),
        }
    );
    // Refines external capability when benchmark separates all distinct bands:
    assert_eq!(
        check_benchmark_capability_adequacy(&full_id, &full_qb),
        CapabilityAdequacyVerdict::Adequate
    );

    // 3. Upstream audit reconciliations (`SuppressionEdition` distinct-voice guard & `colludingReport` invertibility)
    assert_eq!(
        classify_suppression_distinct_voice(0, 0, true, true, true),
        "not_suppression_self_block"
    );
    assert_eq!(
        classify_suppression_distinct_voice(1, 0, true, true, true),
        "suppression_of_correction"
    );
    assert_eq!(
        classify_suppression_distinct_voice(1, 0, true, true, false),
        "dropped_suppression"
    );
    for truth in [false, true] {
        let (reports, literal_majority, inverted_truth) = colluding_report_analysis(truth);
        assert_eq!(reports, [!truth, !truth, !truth]);
        assert_eq!(literal_majority, !truth);
        assert_eq!(inverted_truth, truth);
    }
}

#[test]
fn test_ast06_benchmark_cross_check() {
    let report = inquiry_boundary::blind_source::run_ast06_strong_competitor_benchmark().unwrap();
    assert_eq!(report["baseline_checklist"]["totals"]["wrong_decisions"], 21);
    assert_eq!(
        report["coverage_cost_matched_source_checking_competitor"]["totals"]["wrong_decisions"],
        3
    );
    assert_eq!(report["warrant_audited_evaluator"]["totals"]["wrong_decisions"], 0);
}

#[test]
fn test_ast05_rsi_bounds_ast07_prereg_and_multiturn_ci_cross_check() {
    // 1. AST-05 Unanchored RSI self-score climbs 1 -> 2 -> 3 while external recoverability drops 2 -> 1 -> 0
    let stages = canonical_ast05_degrading_trajectory();
    let anchor = CapabilitySpec {
        name: "external_full_anchor",
        scope_mask: 0b111,
        target_answers: [0, 1, 2],
    };
    let ext_specs = [
        CapabilitySpec {
            name: "ext_qA",
            scope_mask: 0b111,
            target_answers: [1, 0, 0],
        },
        CapabilitySpec {
            name: "ext_qB",
            scope_mask: 0b111,
            target_answers: [0, 1, 0],
        },
    ];
    let summary = audit_rsi_trajectory(&stages, &anchor, &ext_specs);
    assert!(summary.self_scores_strictly_increasing);
    assert_eq!(summary.external_recoverable_counts, vec![2, 1, 0]);
    assert!(summary.adequacy_degraded);
    assert_eq!(summary.anchored_gate_accepts, vec![true, false, false]);

    // Insufficient benchmark anchor (q_A only) cannot guard q_B adequacy:
    let weak_anchor = ext_specs[0];
    let weak_summary = audit_rsi_trajectory(&stages, &weak_anchor, &ext_specs);
    assert_eq!(weak_summary.anchored_gate_accepts, vec![false, false, false]);

    // 2. AST-07 Pre-registered public media protocol validator and identifiability matrix
    let valid_cfg = canonical_ast07_preregistration();
    assert_eq!(validate_ast07_preregistration(&valid_cfg), Ok(()));

    let mut pre_collected = valid_cfg.clone();
    pre_collected.collected_articles = 1;
    assert_eq!(
        validate_ast07_preregistration(&pre_collected),
        Err("AST07_DATA_COLLECTED_BEFORE_PREREG")
    );

    let mut scalar_score = valid_cfg.clone();
    scalar_score.allows_scalar_dark_age_score = true;
    assert_eq!(
        validate_ast07_preregistration(&scalar_score),
        Err("AST07_SCALAR_SCORE_FORBIDDEN")
    );

    let mut intent_cfg = valid_cfg;
    intent_cfg.allows_intent_attribution_from_text = true;
    assert_eq!(
        validate_ast07_preregistration(&intent_cfg),
        Err("AST07_INTENT_INFERENCE_FORBIDDEN")
    );

    assert!(matches!(
        classify_ast07_public_identifiability(Ast07MechanismClass::PubliclyIdentifiableCloneConsensus),
        Ast07IdentifiabilityVerdict::PubliclySeparable { .. }
    ));
    assert!(matches!(
        classify_ast07_public_identifiability(Ast07MechanismClass::UnidentifiablePrivateWriteDenial),
        Ast07IdentifiabilityVerdict::UnderdeterminedMustAbstain { .. }
    ));
    assert_eq!(
        classify_ast07_public_identifiability(Ast07MechanismClass::UnidentifiableReaderBeliefOrIntent),
        Ast07IdentifiabilityVerdict::ProhibitedOutOfScopeClaim
    );

    // 3. Multi-turn sandboxed CI benchmark cross-check
    let mt = inquiry_boundary::blind_source::run_multiturn_sandboxed_ci_benchmark().unwrap();
    assert_eq!(mt["warrant_audited_evaluator"]["wrong_decisions"], 0);
    assert_eq!(mt["warrant_audited_evaluator"]["exact_outcomes"], 8);
}

#[cfg(test)]
mod ast02_standalone {
use std::collections::BTreeMap as Map;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cell { V(i64), Off, Barred }
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode { Strict, SignedOff }
#[derive(Clone, Copy)]
pub(super) struct Probe { pub(super) src: u16, pub(super) cap: u16, pub(super) cost: u64 }
type Row = (usize, usize, u16, Cell);

pub(super) struct Tab {
    m: usize, rows: Vec<Vec<Cell>>, o: Vec<Probe>,
    acl: Vec<(u16,u16)>, ban: Vec<u64>, // forbidden simultaneous subsets
}
pub(super) fn load(n: usize, m: usize, o: &[Probe], acl: &[(u16,u16)], ban: &[u64],
        input: &[Row]) -> Result<Tab, &'static str> {
    if n == 0 { return Err("INCONSISTENT_EMPTY_SCOPE"); }
    if o.len() >= 64 { return Err("ENCODING_LIMIT"); }
    let base = m.checked_add(1).ok_or("ENCODING_LIMIT")?;
    let w = base.checked_add(o.len()).ok_or("ENCODING_LIMIT")?;
    if ban.iter().any(|&s| s == 0 || s >= (1u64 << o.len())) {
        return Err("BAD_PANEL_TERMS");
    }
    let mut a = vec![vec![None; w]; n];
    for &(h,k,src,v) in input {
        if h >= n || k >= w { return Err("UNALIGNED_KEY"); }
        let expected = if k == 0 { 0 } else if k < base { 1 } else { o[k-base].src };
        if src != expected { return Err("UNBOUND_SOURCE"); }
        if let Some(old) = a[h][k] {
            if old != v { return Err("INCONSISTENT_ROWS"); }
        }
        a[h][k] = Some(v);
    }
    let mut rows = Vec::new();
    for line in a {
        let mut row = Vec::new();
        for (k,z) in line.into_iter().enumerate() {
            let err = if k > 0 && k < base { "TARGET_UNEVALUABLE" }
                      else { "MISSING_EVIDENCE" };
            let v = z.ok_or(err)?;
            if k < base && !matches!(v, Cell::V(_)) { return Err(err); }
            row.push(v);
        }
        rows.push(row);
    }
    Ok(Tab { m, rows, o:o.to_vec(), acl:acl.to_vec(), ban:ban.to_vec() })
}
fn bit(j: usize) -> u64 { 1u64 << j }
impl Tab {
    fn end(&self) -> u64 { bit(self.o.len()) }
    fn joint(&self, s: u64) -> bool {
        s < self.end() && self.ban.iter().all(|&f| (s & f) != f)
    }
    fn y(&self, h: usize) -> &[Cell] { &self.rows[h][1..1+self.m] }
    fn read(&self, h: usize, j: usize, mode: Mode) -> Option<Cell> {
        let p = self.o[j];
        if !self.acl.contains(&(p.src,p.cap)) { return None; }
        let v = self.rows[h][1+self.m+j];
        match v {
            Cell::V(_) => Some(v),
            Cell::Off if mode == Mode::SignedOff => Some(v),
            _ => None,
        }
    }
    fn cost(&self, s: u64) -> u128 {
        (0..self.o.len()).filter(|&j| s & bit(j) != 0)
            .map(|j| u128::from(self.o[j].cost)).sum()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cert { Ready(u64,u128), Budget(u64,u128), Impossible }

pub(super) fn panel_opt(t: &Tab, mode: Mode, b: u128) -> Cert {
    let n = t.rows.len();
    let mut live = 0;
    for j in 0..t.o.len() {
        if (0..n).all(|h| t.read(h,j,mode).is_some()) { live |= bit(j); }
    }
    let mut cuts = Vec::new(); // one mask of separators per unresolved pair
    for x in 0..n {
        for y in 0..x {
            if t.rows[x][0] != t.rows[y][0] || t.y(x) == t.y(y) { continue; }
            let mut cut = 0;
            for j in 0..t.o.len() {
                if live & bit(j) != 0 && t.read(x,j,mode) != t.read(y,j,mode) {
                    cut |= bit(j);
                }
            }
            cuts.push(cut);
        }
    }
    let mut best: Option<(u128,u64)> = None;
    for s in 0..t.end() {
        if (s & !live) != 0 || !t.joint(s) { continue; }
        if cuts.iter().all(|&u| (u & s) != 0) {
            let v = (t.cost(s),s);
            if best.map_or(true, |old| v < old) { best = Some(v); }
        }
    }
    match best {
        None => Cert::Impossible,
        Some((k,s)) if k <= b => Cert::Ready(s,k),
        Some((k,s)) => Cert::Budget(s,k),
    }
}

#[derive(Debug)]
enum Why { Joint, Blocked(usize,usize), Split(usize,usize) }
fn panel_replay(t: &Tab, mode: Mode, s: u64)
    -> Result<Map<Vec<Cell>,Vec<Cell>>, Why> {
    if !t.joint(s) { return Err(Why::Joint); }
    let mut first = Map::new();
    let mut clash = None;
    for h in 0..t.rows.len() {
        let mut v = vec![t.rows[h][0]];
        for j in 0..t.o.len() {
            if s & bit(j) != 0 {
                v.push(t.read(h,j,mode).ok_or(Why::Blocked(h,j))?);
            }
        }
        let other = *first.entry(v).or_insert(h);
        if t.y(other) != t.y(h) { clash = Some(Why::Split(other,h)); }
    }
    if let Some(e) = clash { return Err(e); }
    Ok(first.into_iter().map(|(v,h)| (v,t.y(h).to_vec())).collect())
}
pub(super) fn check_panel(t: &Tab, mode: Mode, b: u128, c: Cert) -> bool {
    let min = (0..t.end()).filter(|&s| panel_replay(t,mode,s).is_ok())
                          .map(|s| t.cost(s)).min();
    match c {
        Cert::Impossible => min.is_none(),
        Cert::Ready(s,k) | Cert::Budget(s,k) =>
            min == Some(k) && panel_replay(t,mode,s).is_ok() && t.cost(s) == k
            && (matches!(c, Cert::Ready(..)) == (k <= b)),
    }
}

type Parts = Map<Cell,Vec<usize>>;
pub(super) enum Tree { Stop, Ask(usize,Map<Cell,Tree>) }
pub(super) type Forest = Map<Cell,Tree>; // free initial report selects root
fn roots(t: &Tab) -> Parts {
    let mut v = Parts::new();
    for h in 0..t.rows.len() { v.entry(t.rows[h][0]).or_default().push(h); }
    v
}
fn parts(t: &Tab, mode: Mode, c: &[usize], used: u64, j: usize) -> Option<Parts> {
    if used & bit(j) != 0 || !t.joint(used | bit(j)) { return None; }
    let mut v = Parts::new();
    for &h in c { v.entry(t.read(h,j,mode)?).or_default().push(h); }
    Some(v)
}
fn uniform(t: &Tab, c: &[usize]) -> bool { // called only on occupied nodes
    c.iter().all(|&h| t.y(h) == t.y(c[0]))
}
fn node(t: &Tab, mode: Mode, c: &[usize], used: u64) -> Option<(u128,Tree)> {
    if uniform(t,c) { return Some((0,Tree::Stop)); }
    let mut best: Option<(u128,Tree)> = None;
    'request: for j in 0..t.o.len() {
        let Some(ps) = parts(t,mode,c,used,j) else { continue };
        let mut worst = 0;
        let mut kids = Map::new();
        for (z,hs) in ps {
            let Some((k,tr)) = node(t,mode,&hs,used|bit(j)) else { continue 'request };
            worst = worst.max(k);
            kids.insert(z,tr);
        }
        let k = u128::from(t.o[j].cost) + worst;
        if best.as_ref().map_or(true, |(v,_)| k < *v) {
            best = Some((k,Tree::Ask(j,kids)));
        }
    }
    best
}
pub(super) fn adaptive(t: &Tab, mode: Mode) -> Option<(u128,Forest)> {
    let mut worst = 0;
    let mut f = Forest::new();
    for (p,hs) in roots(t) {
        let (k,tr) = node(t,mode,&hs,0)?;
        worst = worst.max(k);
        f.insert(p,tr);
    }
    Some((worst,f))
}

// Online: "take" is a gated, charging provider. No checker table here.
fn run(f: &Forest, p: Cell, mut take: impl FnMut(usize)->Result<Cell,&'static str>)
    -> Result<Vec<(usize,Cell)>, &'static str> {
    let mut tr = Vec::new();
    let mut at = f.get(&p).ok_or("OFF_MODEL_REPORT")?;
    while let Tree::Ask(j,kids) = at {
        let z = take(*j)?;
        if z == Cell::Barred { return Err("BLOCKED_ACTION"); }
        tr.push((*j,z));
        at = kids.get(&z).ok_or("OFF_MODEL_REPLY")?;
    }
    Ok(tr)
}
// Offline: replay on all rows, regroup by actual transcripts, reprice each path.
fn tree_replay(t: &Tab, mode: Mode, f: &Forest) -> Option<u128> {
    let mut first = Map::new();
    let mut worst = 0;
    for h in 0..t.rows.len() {
        let p = t.rows[h][0];
        let mut s = 0;
        let tr = run(f,p,|j| {
            if j >= t.o.len() || s & bit(j) != 0 { return Err("BAD_REQUEST"); }
            s |= bit(j);
            if !t.joint(s) { return Err("BLOCKED_ACTION"); }
            t.read(h,j,mode).ok_or("BLOCKED_ACTION")
        }).ok()?;
        let y = *first.entry((p,tr)).or_insert(h);
        if t.y(y) != t.y(h) { return None; }
        worst = worst.max(t.cost(s));
    }
    Some(worst)
}
// Lower-bound checker: bounded feasibility, not the optimizing tree's cost fields.
fn bounded(t: &Tab, mode: Mode, c: &[usize], used: u64, b: u128) -> bool {
    uniform(t,c) || (0..t.o.len()).any(|j| {
        let k = u128::from(t.o[j].cost);
        k <= b && parts(t,mode,c,used,j).map_or(false, |ps|
            ps.values().all(|hs| bounded(t,mode,hs,used|bit(j),b-k)))
    })
}
pub(super) fn check_adaptive(t: &Tab, mode: Mode, claim: Option<&(u128,Forest)>) -> bool {
    let wins = |b| roots(t).values().all(|hs| bounded(t,mode,hs,0,b));
    match claim {
        None => !wins(t.cost(t.end()-1)), // upper bound on every read-once path
        Some((k,f)) => tree_replay(t,mode,f) == Some(*k) && (*k == 0 || !wins(*k-1)),
    }
}

pub mod tests {
    use super::*;
    use Cell::{V,Off};
    use Mode::{Strict,SignedOff};
    use Cert::{Ready,Budget,Impossible};

    fn toy(m: usize, costs: &[u64], a: &[&[Cell]]) -> Tab {
        let o: Vec<_> = costs.iter().enumerate().map(|(j,&cost)|
            Probe { src: 10+j as u16, cap: 7, cost }).collect();
        let acl: Vec<_> = o.iter().map(|p| (p.src,p.cap)).collect();
        let mut raw = Vec::new();
        for (h,line) in a.iter().enumerate() {
            for (k,&z) in line.iter().enumerate() {
                let src = if k == 0 { 0 } else if k <= m { 1 } else { o[k-1-m].src };
                raw.push((h,k,src,z));
            }
        }
        load(a.len(),m,&o,&acl,&[],&raw).unwrap()
    }

    #[test] fn four() {
        let mut t = toy(2,&[1,1,1],&[
            &[V(9),V(0),V(0), V(0),V(0),V(0)],
            &[V(9),V(0),V(1), V(0),V(1),V(0)],
            &[V(9),V(1),V(0), V(1),V(0),V(0)],
            &[V(9),V(1),V(1), V(1),V(0),V(1)],
        ]);
        assert_eq!(panel_opt(&t,Strict,2),Budget(7,3));
        assert!(check_panel(&t,Strict,2,Budget(7,3)));
        assert!(!check_panel(&t,Strict,2,Impossible));
        assert!(!check_panel(&t,Strict,2,Ready(3,2)));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));

        t.rows[0][5]=Off; t.rows[1][5]=Off;
        t.rows[2][4]=Off; t.rows[3][4]=Off;
        assert_eq!(panel_opt(&t,Strict,99),Impossible);
        assert!(check_panel(&t,Strict,99,Impossible));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));
    }

    #[test] fn refusals_and_costs() {
        let mut t = toy(1,&[4],&[&[V(0),V(0),Off], &[V(0),V(1),V(7)]]);
        assert!(matches!(panel_replay(&t,Strict,1),Err(Why::Blocked(0,0))));
        assert!(check_adaptive(&t,Strict,None));
        assert_eq!(panel_opt(&t,SignedOff,3),Budget(1,4));
        assert!(check_panel(&t,SignedOff,4,Ready(1,4)));
        t.acl.clear(); // a negative reply is not a permission override
        assert!(check_panel(&t,SignedOff,99,Impossible));

        let d = toy(1,&[1],&[&[V(0),V(0),V(4)], &[V(0),V(1),V(4)]]);
        assert!(matches!(panel_replay(&d,Strict,1),Err(Why::Split(0,1))));
        assert_eq!(panel_opt(&d,Strict,99),Impossible);
        assert!(check_adaptive(&d,Strict,None));

        // Two cheap indicators versus one expensive complete read.
        let mut w = toy(1,&[1,1,5],&[
            &[V(0),V(0), V(0),V(0),V(0)], &[V(0),V(1), V(1),V(0),V(1)],
            &[V(0),V(1), V(0),V(1),V(1)] ]);
        assert_eq!(panel_opt(&w,Strict,2),Ready(3,2));
        assert!(!check_panel(&w,Strict,9,Ready(4,5)));
        w.ban.push(3); // cannot combine cheap indicators
        assert!(check_panel(&w,Strict,2,Budget(4,5)));
    }

    #[test] fn invalid_books() {
        let r = [(0,0,0,V(8)), (0,1,1,V(0)), (0,1,1,V(1))];
        assert_eq!(load(1,1,&[],&[],&[],&r).err(),Some("INCONSISTENT_ROWS"));
        assert_eq!(load(1,1,&[],&[],&[],&r[..1]).err(),Some("TARGET_UNEVALUABLE"));
        assert_eq!(load(0,1,&[],&[],&[],&[]).err(),Some("INCONSISTENT_EMPTY_SCOPE"));
    }
}

}
