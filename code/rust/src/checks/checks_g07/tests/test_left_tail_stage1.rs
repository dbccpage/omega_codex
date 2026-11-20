//! Finite checks for Stage 1 (`DER-14100`, `DER-14101`, `DER-14102`), Rust module
//! `omega_codex_kernels::spine::information::left_tail_stage1`.
//!
//! Scope: exact bounded integer censuses with typed refusal paths (`Refused`), zero floats:
//! 1. Candidate 1 (`C_apart`, `n = 0..=4`): symmetric irreflexive witness tables paired with
//!    endomaps `swap`, checking `Ends` (`U0`), `W0Prop`, `W0Prop + Tight`, `W0Type`,
//!    non-tight two-fibre models at `n = 3, 4`, and negative controls at `n = 0, 1` and
//!    `>= 3` sameness fibres.
//! 2. Candidate 2 (`C_partner`, `n = 0..=4`): exhaustive `2^(n^2)` binary relations checking
//!    symmetric irreflexive total relations under one-step star coverage, two-step connected
//!    coverage, and `PartnerUnique`, alongside `K_{1,2}` (`n = 3`), `K_{2,2}`, `K_4`, and
//!    two-orbit `2 K_2` (`n = 4`).
//! 3. Candidate 3 (`C_descent`, `C_2`, `C_3`, `C_4`): exhaustive `2^k` link-flip holonomy
//!    assignments against compatible global sections (`2` sections at even parity, `0` at odd
//!    parity, including the 3-link twist on `C_3`).
//! 4. Candidate 4 (`C_rewrite`): bounded one-mark word rewrite systems (`<= 2` rules, reach up
//!    to length `6`) under factor and full-word modes, confirming that clean period-two
//!    oscillation requires distinct word lengths (`M` vs `MM` under `lhs + rhs <= 3`).
//! 5. Candidate 5 + `OWE-201` + `OWE-200`: `C_left_tail` bill-table minimality of `BU0`,
//!    bounded former-AST cardinality evaluation (`OneClosed` restricted to `{0, 1}` vs
//!    two-ness entry formers), and exhaustive `Z/2`-equivariant fibre selector checks
//!    separating equivariant `UniqueChoice` from `BinarySelection`.

use omega_codex_kernels::spine::information::left_tail_stage1::{
    all_z2_sets, apart_census_all, apart_census_at, audit_left_tail_yardstick, bill_cost,
    bill_field_size, bill_lean_constructor, bill_verdict, ck_add, ck_add_i64, ck_div,
    ck_i64_from_usize, ck_mul, ck_neg_i64, ck_pow, ck_rem, ck_shl_u32, ck_shr_u32, ck_sub, ck_u32,
    ck_usize_from_u32, classify_unary_rewrite, count_equivariant_selectors, count_same_fibres,
    cycle_descent_census, cycle_global_sections, equivariant_choice_census, eval_former_card,
    former_ast_census, former_ast_depth, is_cotransitive, is_ends_swap, is_one_closed_ast,
    is_tight, is_w0_prop, partner_census_all, partner_census_at, rewrite_census,
    w0_type_bool_readout, FormerAst, LeftTailBill, LeftTailVerdict, Refused, RewriteClass,
    RewriteMode, UnaryRule, Z2Set, ALL_LEFT_TAIL_BILLS,
};

#[test]
fn candidate1_apart_census_exact_counts_and_countermodels() {
    let rows = apart_census_all().expect("apart census within n = 0..=4");
    assert_eq!(rows.len(), 5);

    // Table and endomap space sizes: 2^(n(n-1)/2) tables, n^n swaps (`0^0 = 1`).
    let totals: Vec<(usize, usize, usize, usize)> = rows
        .iter()
        .map(|r| (r.n, r.total_tables, r.total_swaps, r.total_table_swap_pairs))
        .collect();
    assert_eq!(
        totals,
        vec![
            (0, 1, 1, 1),
            (1, 1, 1, 1),
            (2, 2, 4, 8),
            (3, 8, 27, 216),
            (4, 64, 256, 16_384),
        ]
    );

    // `Ends` (`U0`) and `W0Prop + Tight` are inhabited at n = 2 only (count 1).
    let ends_and_tight: Vec<(usize, usize, usize, usize)> = rows
        .iter()
        .map(|r| (r.n, r.ends_swaps, r.ends_table_swap_pairs, r.w0_prop_tight_pairs))
        .collect();
    assert_eq!(
        ends_and_tight,
        vec![
            (0, 0, 0, 0),
            (1, 0, 0, 0),
            (2, 1, 1, 1),
            (3, 0, 0, 0),
            (4, 0, 0, 0),
        ]
    );

    // Cotransitive `W0Prop` and `W0Type` vanish at n = 0, 1 and admit non-tight
    // two-fibre models at n = 3 (3 tables, 6 swap pairs, 12 pointed models) and
    // n = 4 (7 tables = 4 K_{1,3} + 3 K_{2,2}, 60 swap pairs, 48 pointed models).
    let non_tight: Vec<(usize, usize, usize, usize, usize)> = rows
        .iter()
        .map(|r| {
            (
                r.n,
                r.w0_prop_cotrans_pairs,
                r.w0_type_tables,
                r.w0_type_pointed_models,
                r.w0_type_swap_pairs,
            )
        })
        .collect();
    assert_eq!(
        non_tight,
        vec![
            (0, 0, 0, 0, 0),
            (1, 0, 0, 0, 0),
            (2, 1, 1, 2, 1),
            (3, 6, 3, 12, 6),
            (4, 60, 7, 48, 60),
        ]
    );
    // Unconstrained `W0Prop` (without cotransitivity) also vanishes at n = 0, 1,
    // equals 1 at n = 2, 6 at n = 3, and exceeds 60 at n = 4 (including P_4).
    assert_eq!(rows[0].w0_prop_pairs, 0);
    assert_eq!(rows[1].w0_prop_pairs, 0);
    assert_eq!(rows[2].w0_prop_pairs, 1);
    assert_eq!(rows[3].w0_prop_pairs, 6);
    assert!(rows[4].w0_prop_pairs > rows[4].w0_prop_cotrans_pairs);

    // Negative control: zero cotransitive tables with >= 3 fibres satisfy W0Prop or W0Type.
    for r in &rows {
        assert_eq!(r.three_or_more_fibre_models, 0, "three-fibre control at n = {}", r.n);
    }

    // Explicit 3-point two-fibre countermodel ({0} vs {1, 2}) and its induced Bool readout.
    let tri_two_fibre = vec![
        vec![false, true, true],
        vec![true, false, false],
        vec![true, false, false],
    ];
    assert_eq!(is_cotransitive(&tri_two_fibre), Ok(true));
    assert_eq!(is_tight(&tri_two_fibre), Ok(false));
    assert_eq!(count_same_fibres(&tri_two_fibre), Ok(2));
    assert_eq!(is_w0_prop(&tri_two_fibre, &[1, 0, 0]), Ok(true));
    assert_eq!(is_ends_swap(&[1, 0, 0]), Ok(false));
    assert_eq!(w0_type_bool_readout(&tri_two_fibre, 0, 1), Ok(vec![false, true, true]));
    assert_eq!(w0_type_bool_readout(&tri_two_fibre, 1, 0), Ok(vec![true, false, false]));

    // Explicit 3-fibre table K_3 on n = 3 fails W0Type twoFibre.
    let k3 = vec![
        vec![false, true, true],
        vec![true, false, true],
        vec![true, true, false],
    ];
    assert_eq!(count_same_fibres(&k3), Ok(3));
    assert_eq!(
        w0_type_bool_readout(&k3, 0, 1),
        Err(Refused::InvalidModel { reason: "w0_type_bool_readout violates twoFibre" })
    );
}

#[test]
fn candidate2_partner_relation_census_and_k22_countermodel() {
    let rows = partner_census_all().expect("partner census within n = 0..=4");
    assert_eq!(rows.len(), 5);

    let summary: Vec<(usize, usize, usize, usize, usize, usize, usize, usize)> = rows
        .iter()
        .map(|r| {
            (
                r.n,
                r.total_relations,
                r.symm_irrefl_relations,
                r.symm_irrefl_total,
                r.rel_partner_one_step,
                r.rel_partner_two_step_connected,
                r.functional_involutions_any_orbit,
                r.unique_single_orbit,
            )
        })
        .collect();
    assert_eq!(
        summary,
        vec![
            // n, 2^(n^2), symm_irrefl, total, 1-step, 2-step, functional_any, unique_1_orbit
            (0, 1, 1, 1, 0, 0, 1, 0),
            (1, 2, 1, 0, 0, 0, 0, 0),
            (2, 16, 2, 1, 1, 1, 1, 1),
            (3, 512, 8, 4, 4, 4, 0, 0),
            (4, 65_536, 64, 41, 23, 38, 3, 0),
        ]
    );

    // Specific named countermodels:
    // - K_{1,2} at n = 3 has 3 hub placements;
    // - K_{2,2} at n = 4 has 3 bipartitions (each 2-step connected, 0-count in 1-step, non-functional);
    // - K_4 at n = 4 has 1 complete off-diagonal relation;
    // - functional involutions at n = 4 have count 3 (2 K_2), all with 2 orbits so 0 single-orbit.
    assert_eq!(rows[3].k12_star_models, 3);
    assert_eq!(rows[4].k22_bipartite_models, 3);
    assert_eq!(rows[4].k4_complete_models, 1);
    assert_eq!(rows[2].unique_single_orbit, 1);
    for n in [0usize, 1, 3, 4] {
        assert_eq!(rows[n].unique_single_orbit, 0, "unique_single_orbit must vanish at n = {n}");
    }
}

#[test]
fn candidate3_cycle_descent_holonomy_c2_c3_c4() {
    let c2 = cycle_descent_census(2).expect("C_2 descent");
    let c3 = cycle_descent_census(3).expect("C_3 descent");
    let c4 = cycle_descent_census(4).expect("C_4 descent");

    assert!(c2.parity_exact_match);
    assert_eq!((c2.total_flip_assignments, c2.two_section_assignments, c2.zero_section_assignments), (4, 2, 2));

    assert!(c3.parity_exact_match);
    assert_eq!((c3.total_flip_assignments, c3.two_section_assignments, c3.zero_section_assignments), (8, 4, 4));

    assert!(c4.parity_exact_match);
    assert_eq!((c4.total_flip_assignments, c4.two_section_assignments, c4.zero_section_assignments), (16, 8, 8));

    // Canonical 3-link twisted bundle (two identity links + one flip link) has 0 global sections,
    // whereas trivial 3-link bundle and two-flip 3-link bundle each have 2 opposite global sections.
    assert!(cycle_global_sections(&[false, false, true]).expect("twisted C_3").is_empty());
    assert_eq!(
        cycle_global_sections(&[false, false, false]).expect("trivial C_3"),
        vec![vec![false, false, false], vec![true, true, true]]
    );
    assert_eq!(
        cycle_global_sections(&[true, true, false]).expect("even-flip C_3"),
        vec![vec![false, true, false], vec![true, false, true]]
    );
}

#[test]
fn candidate4_bounded_one_mark_rewrite_census() {
    let summary = rewrite_census().expect("1-mark rewrite census");
    // 12 base rules (lhs in 1..=3, rhs in 0..=3) -> 1 + 12 + 66 = 79 rule sets of <= 2 rules.
    assert_eq!(summary.total_rule_sets_le2, 79);

    // Under factor rewriting from "M", zero rule sets give a clean 2-state oscillation:
    // every non-halting, non-self-looping rule from length 1 grows past length 3.
    assert_eq!(summary.factor_two_state_oscillation, 0);
    assert_eq!(summary.factor_multi_state, 0);
    assert_eq!(
        ck_add(summary.factor_fixed_or_absorbing, summary.factor_growing, "factor partition"),
        Ok(79)
    );

    // Under full-word rewriting on lhs in 1..=3, rhs in 0..=3, exact 2 rule sets oscillate
    // from seed 1 (`1 <-> 2` and `1 <-> 3`), and under rule word length `lhs + rhs <= 3`
    // (`22` rule sets), exact 1 rule set oscillates (`M <-> MM`, lengths 1 and 2).
    assert_eq!(summary.full_word_two_state_oscillation, 2);
    assert_eq!(summary.full_word_growing, 0);
    assert_eq!(summary.short_rule_sets_le2, 22);
    assert_eq!(summary.short_full_word_two_state, 1);
    assert!(summary.oscillation_requires_distinct_lengths);
    assert_eq!(summary.le3_invariant_two_word_involutions, 15);

    // Spot-check the three named failure modes + the 2-word exchange.
    assert_eq!(
        classify_unary_rewrite(&[UnaryRule { lhs: 1, rhs: 1 }], RewriteMode::FullWord, 6),
        Ok(RewriteClass::FixedOrAbsorbing)
    );
    assert_eq!(
        classify_unary_rewrite(&[UnaryRule { lhs: 1, rhs: 0 }], RewriteMode::Factor, 6),
        Ok(RewriteClass::FixedOrAbsorbing)
    );
    assert_eq!(
        classify_unary_rewrite(&[UnaryRule { lhs: 1, rhs: 2 }], RewriteMode::Factor, 6),
        Ok(RewriteClass::Growing)
    );
    assert_eq!(
        classify_unary_rewrite(
            &[UnaryRule { lhs: 1, rhs: 2 }, UnaryRule { lhs: 2, rhs: 1 }],
            RewriteMode::FullWord,
            6
        ),
        Ok(RewriteClass::TwoStateOscillation { len_a: 1, len_b: 2 })
    );
}

#[test]
fn candidate5_yardstick_minimality_and_owe201_owe200_checks() {
    // 1. Candidate 5: C_left_tail bill yardstick minimality of BU0.
    let yardstick = audit_left_tail_yardstick().expect("yardstick audit");
    assert_eq!(yardstick.rank_zero_interpreting_u0, 0);
    assert_eq!(
        yardstick.refuted_candidate_bills,
        vec![
            LeftTailBill::BApartProp,
            LeftTailBill::BApartType,
            LeftTailBill::BPartnerRel,
            LeftTailBill::BLocalBundle,
            LeftTailBill::BOneMarkStep,
        ]
    );
    assert_eq!(
        yardstick.minimal_u0_interpreting_bills,
        vec![LeftTailBill::BU0, LeftTailBill::BU0FieldEliminated]
    );
    assert_eq!(bill_cost(LeftTailBill::BU0), (1, 0));
    assert_eq!(bill_cost(LeftTailBill::BU0FieldEliminated), (1, 0));
    assert!(bill_cost(LeftTailBill::BOriented).1 > bill_cost(LeftTailBill::BU0).1);

    // 2. OWE-201: OneClosed former AST evaluator stays in {0, 1}; >= 2 requires two-ness entry,
    //    with genuine depth-3 trees exercised.
    let formers = former_ast_census().expect("former AST census");
    assert!(formers.total_asts_evaluated >= 1_000);
    assert_eq!(formers.max_depth_evaluated, 3);
    assert!(formers.depth_three_asts >= 400);
    assert!(formers.one_closed_asts >= 100);
    assert_eq!(formers.one_closed_exceeding_one, 0);
    assert!(formers.twoness_asts_reaching_two_or_more > 0);
    assert!(formers.all_two_or_more_outside_one_closed);

    // Explicit composite OneClosed AST: Pi over domain of size 2 into Quot(Prod(Unit, PliftProp(true))) = 1.
    let comp_one = FormerAst::Pi {
        domain_card: 2,
        fibres: vec![
            FormerAst::Quot {
                base: Box::new(FormerAst::Prod(
                    Box::new(FormerAst::Unit),
                    Box::new(FormerAst::PliftProp(true)),
                )),
                num_classes: 1,
            },
            FormerAst::Sigma {
                base: Box::new(FormerAst::Unit),
                fibres: vec![FormerAst::Subtype { base: Box::new(FormerAst::Unit), kept_mask: 1 }],
            },
        ],
    };
    assert!(is_one_closed_ast(&comp_one));
    assert_eq!(eval_former_card(&comp_one), Ok(1));

    // Side-condition boundary fixtures: Sigma over BoolCarrier, Pi with BoolCarrier fibre,
    // Sum(Unit, Unit), Option(Unit), and PairWitness each evaluate to 2 and lie outside OneClosed.
    for two_ast in [
        FormerAst::PairWitness,
        FormerAst::BoolCarrier,
        FormerAst::OptionFormer(Box::new(FormerAst::Unit)),
        FormerAst::SumFormer(Box::new(FormerAst::Unit), Box::new(FormerAst::Unit)),
        FormerAst::Sigma {
            base: Box::new(FormerAst::BoolCarrier),
            fibres: vec![FormerAst::Unit, FormerAst::Unit],
        },
        FormerAst::Pi { domain_card: 1, fibres: vec![FormerAst::BoolCarrier] },
    ] {
        assert!(!is_one_closed_ast(&two_ast));
        assert_eq!(eval_former_card(&two_ast), Ok(2));
    }

    // 3. OWE-200: Exhaustive Z/2-equivariant fibre selector check (`|I| in 1..=2`, `|Y| in 2..=4`).
    assert_eq!(all_z2_sets(1).expect("Z2 n=1").len(), 1);
    assert_eq!(all_z2_sets(2).expect("Z2 n=2").len(), 2);
    assert_eq!(all_z2_sets(3).expect("Z2 n=3").len(), 4);
    assert_eq!(all_z2_sets(4).expect("Z2 n=4").len(), 10);

    let eq_census = equivariant_choice_census().expect("Z/2 equivariant census");
    assert_eq!(eq_census.z2_pair_contexts, 48);
    assert!(eq_census.total_single_valued_relations > 0);
    // 100% of equivariant total single-valued relations admit a unique equivariant selector.
    assert_eq!(eq_census.unique_choice_failures, 0);
    // Equivariant unordered two-fibre relations split into solvable and obstructed instances.
    assert!(eq_census.two_fibre_with_selector > 0);
    assert!(eq_census.two_fibre_without_selector > 0);
    assert!(eq_census.orbit_unique_without_selector > 0);

    // Minimal separating Z/2 context: I = ({0}, id), Y = ({0, 1, 2}, swap 0 <-> 1, fix 2).
    // Single-valued equivariant R(0, 2) has 1 equivariant selector (f(0) = 2), while
    // orbit-unique two-fibre equivariant R'(0, 0) = R'(0, 1) = true has 0 equivariant selectors.
    let dom1 = Z2Set { size: 1, act: vec![0] };
    let cod3 = Z2Set { size: 3, act: vec![1, 0, 2] };
    assert_eq!(count_equivariant_selectors(&dom1, &cod3, &[vec![false, false, true]]), Ok(1));
    assert_eq!(count_equivariant_selectors(&dom1, &cod3, &[vec![true, true, false]]), Ok(0));
}

#[test]
fn explicit_refusal_paths_overflow_domain_and_arity() {
    // Checked arithmetic overflow refusals
    assert_eq!(ck_add(usize::MAX, 1, "test add"), Err(Refused::Overflow { op: "test add" }));
    assert_eq!(ck_sub(0, 1, "test sub"), Err(Refused::Overflow { op: "test sub" }));
    assert_eq!(ck_mul(usize::MAX, 2, "test mul"), Err(Refused::Overflow { op: "test mul" }));
    assert_eq!(ck_div(5, 0, "test div"), Err(Refused::Overflow { op: "test div" }));
    assert_eq!(ck_rem(5, 0, "test rem"), Err(Refused::Overflow { op: "test rem" }));
    assert_eq!(ck_pow(usize::MAX, 2, "test pow"), Err(Refused::Overflow { op: "test pow" }));
    assert_eq!(ck_shl_u32(1, 32, "test shl"), Err(Refused::Overflow { op: "test shl" }));
    assert_eq!(ck_shr_u32(1, 32, "test shr"), Err(Refused::Overflow { op: "test shr" }));
    assert_eq!(ck_add_i64(i64::MAX, 1, "test i64 add"), Err(Refused::Overflow { op: "test i64 add" }));
    assert_eq!(ck_neg_i64(i64::MIN, "test i64 neg"), Err(Refused::Overflow { op: "test i64 neg" }));
    assert_eq!(ck_usize_from_u32(7, "ok u32->usize"), Ok(7));
    if usize::BITS > 32 {
        assert_eq!(ck_u32(usize::MAX, "test u32 cast"), Err(Refused::Overflow { op: "test u32 cast" }));
        assert_eq!(
            ck_i64_from_usize(usize::MAX, "test i64 cast"),
            Err(Refused::Overflow { op: "test i64 cast" })
        );
    }

    // DomainBound refusals on census parameters
    assert_eq!(
        apart_census_at(5),
        Err(Refused::DomainBound { param: "n", given: 5, max: 4 })
    );
    assert_eq!(
        partner_census_at(5),
        Err(Refused::DomainBound { param: "n", given: 5, max: 4 })
    );
    assert_eq!(
        cycle_descent_census(9),
        Err(Refused::DomainBound { param: "cycle_len", given: 9, max: 8 })
    );
    assert_eq!(
        cycle_descent_census(1),
        Err(Refused::InvalidModel { reason: "cycle_len must be at least 2" })
    );
    assert_eq!(
        classify_unary_rewrite(&[], RewriteMode::FullWord, 13),
        Err(Refused::DomainBound { param: "cap", given: 13, max: 12 })
    );
    assert_eq!(
        classify_unary_rewrite(&[UnaryRule { lhs: 0, rhs: 1 }], RewriteMode::FullWord, 6),
        Err(Refused::InvalidModel { reason: "rule length outside lhs in 1..=3, rhs in 0..=3" })
    );
    assert_eq!(
        all_z2_sets(0),
        Err(Refused::DomainBound { param: "n", given: 0, max: 4 })
    );

    // FormerAst structural refusal paths AND deep cardinality overflow refusal
    assert_eq!(
        eval_former_card(&FormerAst::Sigma {
            base: Box::new(FormerAst::BoolCarrier),
            fibres: vec![FormerAst::Unit],
        }),
        Err(Refused::InvalidModel { reason: "Sigma fibres length must match base cardinality" })
    );
    assert_eq!(
        eval_former_card(&FormerAst::Pi { domain_card: 2, fibres: vec![FormerAst::Unit] }),
        Err(Refused::InvalidModel { reason: "Pi fibres length must match domain_card" })
    );
    assert_eq!(
        eval_former_card(&FormerAst::Quot { base: Box::new(FormerAst::Empty), num_classes: 1 }),
        Err(Refused::InvalidModel { reason: "Quot over empty base must have 0 classes" })
    );
    assert_eq!(
        eval_former_card(&FormerAst::Quot { base: Box::new(FormerAst::Unit), num_classes: 2 }),
        Err(Refused::InvalidModel {
            reason: "Quot over inhabited base requires 1..=base_card classes"
        })
    );

    // Build a binary Prod tower of BoolCarrier of height 7 (`2^(2^7)` -> overflows usize)
    let mut big = FormerAst::BoolCarrier;
    for _ in 0..7 {
        big = FormerAst::Prod(Box::new(big.clone()), Box::new(big));
    }
    assert_eq!(former_ast_depth(&big), Ok(7));
    assert_eq!(eval_former_card(&big), Err(Refused::Overflow { op: "eval_former_card Prod" }));
    assert_eq!(
        ck_shl_u32(0x8000_0000, 1, "review probe"),
        Err(Refused::Overflow { op: "review probe" })
    );

    // Non-square / ragged apart tables and malformed Z2Set / relation shapes are refused
    let ragged = vec![vec![false, false], vec![false]];
    let wide = vec![vec![false, true, true], vec![true, false, true]];
    assert_eq!(
        is_cotransitive(&ragged),
        Err(Refused::InvalidModel { reason: "apart table must be square in is_cotransitive" })
    );
    assert_eq!(
        is_tight(&wide),
        Err(Refused::InvalidModel { reason: "apart table must be square in is_tight" })
    );
    assert_eq!(
        count_same_fibres(&ragged),
        Err(Refused::InvalidModel { reason: "apart table must be square in count_same_fibres" })
    );
    assert_eq!(
        is_w0_prop(&wide, &[1, 0]),
        Err(Refused::InvalidModel { reason: "apart table must be square in is_w0_prop" })
    );
    assert_eq!(
        w0_type_bool_readout(&wide, 0, 1),
        Err(Refused::InvalidModel { reason: "apart table must be square in w0_type_bool_readout" })
    );

    let ok_dom = Z2Set { size: 1, act: vec![0] };
    let bad_cod = Z2Set { size: 2, act: vec![1, 1] };
    let ok_cod = Z2Set { size: 2, act: vec![1, 0] };
    assert_eq!(
        count_equivariant_selectors(&ok_dom, &bad_cod, &[vec![false, false]]),
        Err(Refused::InvalidModel { reason: "invalid codomain Z2Set in count_equivariant_selectors" })
    );
    assert_eq!(
        count_equivariant_selectors(&ok_dom, &ok_cod, &[vec![false, false, true]]),
        Err(Refused::InvalidModel {
            reason: "relation column count mismatch in count_equivariant_selectors"
        })
    );

    // Asymmetric or reflexive apart tables violate `TypeApart` (`irrefl` + `symm`)
    let asym = vec![vec![false, true], vec![false, false]];
    let refl_bad = vec![vec![true]];
    let non_cotrans = vec![
        vec![false, true, false],
        vec![true, false, false],
        vec![false, false, false],
    ];
    assert_eq!(
        omega_codex_kernels::spine::information::left_tail_stage1::count_w0_type_pointed(&asym),
        Ok(0)
    );
    assert_eq!(is_w0_prop(&asym, &[1, 0]), Ok(false));
    assert!(matches!(
        w0_type_bool_readout(&asym, 0, 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        count_same_fibres(&refl_bad),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        count_same_fibres(&non_cotrans),
        Err(Refused::InvalidModel { .. })
    ));
}

#[test]
fn candidate5_lean_and_rust_bill_tables_match_row_for_row() {
    let root = std::env::var("OMEGA_CODEX_ROOT").unwrap_or_else(|_| {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../..")
            .to_string_lossy()
            .into_owned()
    });
    let lean_path = std::path::Path::new(&root).join("lean4/WitnessedDifference/LeftTailMinimality.lean");
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));

    fn parse_match_block<'a>(src: &'a str, header: &str) -> Vec<(&'a str, &'a str)> {
        let start = src
            .find(header)
            .unwrap_or_else(|| panic!("missing Lean block `{header}`"));
        let rest = &src[start + header.len()..];
        let mut out = Vec::new();
        for line in rest.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() && !out.is_empty() {
                break;
            }
            if let Some(arm) = trimmed.strip_prefix("| .") {
                let (ctor, rhs) = arm
                    .split_once("=>")
                    .unwrap_or_else(|| panic!("malformed match arm `{trimmed}`"));
                out.push((ctor.trim(), rhs.trim()));
            } else if !out.is_empty() {
                break;
            }
        }
        out
    }

    // 1. Parse `inductive LeftTailCandidate where` constructors
    let ind_start = lean_src
        .find("inductive LeftTailCandidate where")
        .expect("LeftTailCandidate declaration");
    let mut lean_ctors: Vec<&str> = Vec::new();
    for line in lean_src[ind_start..].lines().skip(1) {
        let t = line.trim();
        if let Some(c) = t.strip_prefix("| ") {
            lean_ctors.push(c.trim());
        } else {
            break;
        }
    }
    assert_eq!(lean_ctors.len(), ALL_LEFT_TAIL_BILLS.len());

    let field_sizes = parse_match_block(&lean_src, "def LeftTailCandidate.fieldSize : LeftTailCandidate → Nat");
    let twoness_ranks = parse_match_block(&lean_src, "def LeftTailCandidate.twonessRank : LeftTailCandidate → Nat");
    let extra_prices = parse_match_block(&lean_src, "def LeftTailCandidate.extraPrice : LeftTailCandidate → Nat");
    let verdicts = parse_match_block(&lean_src, "def LeftTailCandidate.verdict : LeftTailCandidate → LeftTailVerdict");

    assert_eq!(field_sizes.len(), 14);
    assert_eq!(twoness_ranks.len(), 14);
    assert_eq!(extra_prices.len(), 14);
    assert_eq!(verdicts.len(), 14);

    for (idx, &bill) in ALL_LEFT_TAIL_BILLS.iter().enumerate() {
        let ctor = bill_lean_constructor(bill);
        assert_eq!(lean_ctors[idx], ctor, "constructor order mismatch at row {idx}");
        assert_eq!(field_sizes[idx].0, ctor);
        assert_eq!(field_sizes[idx].1.parse::<usize>().unwrap(), bill_field_size(bill));

        let (k, m) = bill_cost(bill);
        assert_eq!(twoness_ranks[idx].0, ctor);
        assert_eq!(twoness_ranks[idx].1.parse::<usize>().unwrap(), k, "twonessRank mismatch on {ctor}");
        assert_eq!(extra_prices[idx].0, ctor);
        assert_eq!(extra_prices[idx].1.parse::<usize>().unwrap(), m, "extraPrice mismatch on {ctor}");

        let expected_lean_verdict = match bill_verdict(bill) {
            LeftTailVerdict::RefutedCountermodel => ".refutedCountermodel",
            LeftTailVerdict::RequiresChoicePrice => ".requiresChoicePrice",
            LeftTailVerdict::ConstructivelyInterprets => ".constructivelyInterprets",
        };
        assert_eq!(verdicts[idx].0, ctor);
        assert_eq!(verdicts[idx].1, expected_lean_verdict, "verdict mismatch on {ctor}");
    }
}
