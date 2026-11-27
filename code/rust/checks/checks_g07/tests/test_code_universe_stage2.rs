//! Finite checks for Stage 2 (`DER-14200`, `DER-14201`, `DER-14202`), Rust module
//! `omega_codex_kernels::spine::information::code_universe_stage2`.
//!
//! Scope: exact bounded censuses with typed refusal paths (`Refused`), zero floats:
//! 1. Code Universe Evaluator (`DER-14200` / `OWE-201`): cardinality and witness-table
//!    interpreter for `UCode` (`Empty`, `Unit`, `Floor(k)`, `Sigma`, `Pi`, `Subtype`,
//!    `Quot`, bounded-depth `W`), checking `NoFloor(c) => |El(c)| <= 1`, `|F| <= 1 =>
//!    |El(c)| <= 1`, two-ness entry at `Floor(2)`, and `El(c) <-> HostCarrier` bijections.
//! 2. `WTree` Succession & Functional Step-Recursion (`DER-14201` / `OWE-250`, `OWE-251`):
//!    pure tree-represented naturals (`ZeroLeaf`, `SuccNode`) with zero integer arithmetic
//!    inside `WTree`, `step_rec`, or `add_w`, checking Peano laws, `add_w` commutativity,
//!    associativity, identity, and cancellation up to depth `8` against checked integer
//!    conversion, plus the 2-state cyclic `(Bool, false, !)` non-initial countermodel.
//! 3. R3 Translation & Record-Totals Replay (`DER-14202` / `OWE-34`, `OWE-35`): commuting
//!    translation non-uniqueness on a 5-state `MonotoneHost` alongside run-injective
//!    uniqueness on `occStep`, and bounded `RSt16 -> AggregateTotals` step homomorphism,
//!    potential/mass preservation, and non-lifting aggregate step counterexamples.

use omega_codex_kernels::spine::information::code_universe_stage2::{
    add_w, audit_wtree_peano_and_addition, bijection_count, ck_add, ck_div, ck_factorial, ck_mul,
    ck_pow, ck_rem, ck_shl_u32, ck_shr_u32, ck_sub, ck_u32, ck_usize_from_u32, coarse_equiv_table,
    code_universe_census, construct_host_bijection, cyclic_two_state_census,
    cyclic_two_state_solutions, discrete_equiv_table, enabled_step16_transitions, eval_ucode_card,
    eval_ucode_witnesses, glue_term, is_aggregate_step, is_valid_bijection,
    is_valid_monotone_host, is_valid_sim, no_floor, no_floor_strict, quotient_representatives,
    record_totals_census, replay_owe34_translation_checks, rst_is_wf, rst_mass, rst_potential,
    run_finite_sys, step_rec, succ_w, totals_mass, totals_of_rst, totals_potential,
    trace_visited_cores, translate_history, ucode_arrow, ucode_prod, wtree_from_usize,
    wtree_to_usize, zero_w, AggregateTotals, Atom16, CodeBijection, FiniteMonotoneHost, FiniteSim,
    FiniteStepSystem, RSt16, Refused, Rel16, Step16Kind, UCode, WTree,
};

#[test]
fn der14200_code_universe_no_floor_and_bijection_census() {
    let summary = code_universe_census().expect("Stage 2 code universe census");
    assert!(summary.total_codes_evaluated >= 1_000);
    assert!(summary.strict_no_floor_codes >= 100);
    assert!(summary.closure_no_floor_codes > summary.strict_no_floor_codes);

    // Every NoFloor code (including Pi over Floor(2) into Unit and W over Unit with Floor(2) arity)
    // has decoded cardinality <= 1, and every U(F) code with |F| <= 1 has cardinality <= 1.
    assert_eq!(summary.no_floor_exceeding_one, 0);
    assert_eq!(summary.floor_le_one_exceeding_one, 0);
    assert!(summary.floor_two_reaching_two_or_more > 0);
    assert_eq!(summary.witness_card_mismatches, 0);
    assert_eq!(summary.host_bijection_failures, 0);

    // Enlarged NoFloor spot-checks: Pi(Floor(2), [Unit, Unit]) and W(Unit, [Floor(2)], depth 3)
    // mention Floor(2) in domain/arity yet satisfy no_floor(c) and decode to 1 witness.
    let pi_into_unit = ucode_arrow(UCode::Floor(2), UCode::Unit).expect("arrow Floor(2)->Unit");
    assert!(!no_floor_strict(&pi_into_unit));
    assert!(no_floor(&pi_into_unit));
    assert_eq!(eval_ucode_card(&pi_into_unit), Ok(1));
    assert_eq!(eval_ucode_witnesses(&pi_into_unit).expect("pi witnesses").len(), 1);

    let w_unit_shape = UCode::W {
        shape: Box::new(UCode::Unit),
        arities: vec![UCode::Floor(2)],
        depth_bound: 3,
    };
    assert!(!no_floor_strict(&w_unit_shape));
    assert!(no_floor(&w_unit_shape));
    // Depth 1: 1 * 0^2 = 0; Wait -> Floor(2) has positive arity 2 so W(Unit, Floor(2)) has 0 finite trees!
    assert_eq!(eval_ucode_card(&w_unit_shape), Ok(0));
    assert!(eval_ucode_witnesses(&w_unit_shape).expect("w_unit_shape witnesses").is_empty());

    let w_unit_empty_arity = UCode::W {
        shape: Box::new(UCode::Unit),
        arities: vec![UCode::Empty],
        depth_bound: 3,
    };
    assert!(no_floor_strict(&w_unit_empty_arity));
    assert_eq!(eval_ucode_card(&w_unit_empty_arity), Ok(1));

    // Two-ness entry at Floor(2): reaches cardinalities 2, 3, 4, 6 with exact bijection counts n!
    let floor2 = UCode::Floor(2);
    let sigma_1_plus_2 = UCode::Sigma {
        base: Box::new(UCode::Floor(2)),
        fibres: vec![UCode::Unit, UCode::Floor(2)],
    };
    let prod_2_by_2 = ucode_prod(UCode::Floor(2), UCode::Floor(2)).expect("2 x 2");
    let succ_w_depth4 = UCode::W {
        shape: Box::new(UCode::Floor(2)),
        arities: vec![UCode::Empty, UCode::Unit],
        depth_bound: 4,
    };

    for (code, expected_card, expected_bijections) in [
        (UCode::Empty, 0usize, 1usize),
        (UCode::Unit, 1, 1),
        (floor2, 2, 2),
        (sigma_1_plus_2, 3, 6),
        (prod_2_by_2, 4, 24),
        (succ_w_depth4, 4, 24),
    ] {
        assert_eq!(eval_ucode_card(&code), Ok(expected_card));
        let (el_w, host_w, bij) = construct_host_bijection(&code).expect("host bijection");
        assert_eq!(el_w.len(), expected_card);
        assert_eq!(host_w.len(), expected_card);
        assert_eq!(is_valid_bijection(&bij, el_w.len(), host_w.len()), Ok(true));
        assert_eq!(bijection_count(el_w.len(), host_w.len()), Ok(expected_bijections));
    }

    // Negative controls on bijection_count and CodeBijection: mismatched sizes give 0 bijections.
    assert_eq!(bijection_count(2, 3), Ok(0));
    assert_eq!(
        is_valid_bijection(&CodeBijection { forward: vec![0, 0], backward: vec![0, 1] }, 2, 2),
        Ok(false)
    );
}

#[test]
fn der14201_wtree_peano_step_rec_addition_and_cyclic_obstruction() {
    // 1. Pure WTree construction, Peano laws, step_rec, and add_w up to depth 8 (9^3 = 729 triples).
    let audit = audit_wtree_peano_and_addition(8).expect("WTree audit up to depth 8");
    assert_eq!(audit.trees_checked, 9);
    assert_eq!(audit.pairs_checked, 81);
    assert_eq!(audit.triples_checked, 729);
    assert_eq!(audit.peano_failures, 0);
    assert_eq!(audit.step_rec_law_failures, 0);
    assert_eq!(audit.identity_failures, 0);
    assert_eq!(audit.succ_shift_failures, 0);
    assert_eq!(audit.comm_failures, 0);
    assert_eq!(audit.assoc_failures, 0);
    assert_eq!(audit.cancel_failures, 0);
    assert_eq!(audit.integer_bridge_mismatches, 0);

    // Direct tree-level spot check with zero integer calls in zero_w / succ_w / step_rec / add_w:
    let t0 = zero_w();
    let t1 = succ_w(zero_w());
    let t2 = succ_w(succ_w(zero_w()));
    let t3 = succ_w(succ_w(succ_w(zero_w())));
    assert_ne!(t1, t0);
    assert_eq!(add_w(&t1, &t2), t3);
    assert_eq!(add_w(&t2, &t1), t3);
    assert_eq!(
        step_rec(WTree::ZeroLeaf, &|prev, _acc| prev.clone(), &t3),
        t2,
        "predecessor via step_rec uses the structural predecessor argument directly"
    );

    // 2. Non-initial 2-state cyclic pointed countermodel (Bool, false, !):
    // Across all 1 + 8 + 81 + 1024 = 1,114 pointed target algebras (C = {0..m-1}, c0, f) for m in 1..=4,
    // functional step-recursion has 0 solutions whenever f(f(c0)) != c0, and 1 unique solution when f(f(c0)) == c0.
    let cyc = cyclic_two_state_census().expect("cyclic 2-state census");
    assert_eq!(cyc.target_algebras_checked, 1_114);
    assert!(cyc.non_involutive_at_c0 > 0);
    assert_eq!(cyc.non_involutive_with_any_solution, 0);
    assert!(cyc.involutive_at_c0 > 0);
    assert_eq!(cyc.involutive_unique_solution_failures, 0);
    assert_eq!(
        ck_add(cyc.non_involutive_at_c0, cyc.involutive_at_c0, "cyclic partition"),
        Ok(1_114)
    );

    // Explicit m = 2 and m = 3 fixtures:
    // - On m = 2, constant map f = [1, 1] with c0 = 0 has s = f(0) = 1 and f(s) = 1 != 0 -> 0 solutions.
    assert!(cyclic_two_state_solutions(0, &[1, 1]).expect("const 1").is_empty());
    // - On m = 3, truncated successor f = [1, 2, 2] with c0 = 0 has s = f(0) = 1 and f(s) = 2 != 0 -> 0 solutions.
    assert!(cyclic_two_state_solutions(0, &[1, 2, 2]).expect("trunc succ").is_empty());
    // - On m = 2, swap f = [1, 0] with c0 = 0 has s = 1 and f(s) = 0 == c0 -> 1 solution ([0, 1]).
    assert_eq!(cyclic_two_state_solutions(0, &[1, 0]), Ok(vec![[0, 1]]));
}

#[test]
fn der14202_owe34_commuting_translation_non_uniqueness_and_occ_uniqueness() {
    let rep = replay_owe34_translation_checks().expect("OWE-34 replay");
    assert!(rep.host_valid);
    assert!(rep.sim_direct_valid);
    assert!(rep.sim_detour_valid);
    assert!(rep.same_state_encoding);

    // 1. Endpoint state observations agree across all 2 * 31 = 62 histories of length 0..=4.
    assert_eq!(rep.endpoint_histories_checked, 62);
    assert_eq!(rep.endpoint_mismatches, 0);

    // 2. For fixed enc, target event lists differ in step count (1 vs 2), intermediate cores
    // ([10, 30] vs [10, 20, 30]), and off-image end core from state 3 sharing start core 10.
    assert_eq!(rep.direct_trace_len, 1);
    assert_eq!(rep.detour_trace_len, 2);
    assert_eq!(rep.direct_visited_cores, vec![10, 30]);
    assert_eq!(rep.detour_visited_cores, vec![10, 20, 30]);
    assert!(rep.off_image_shared_start_core);
    assert!(rep.off_image_end_cores_differ);

    // 3. On run-injective `occStep`, fixed enc(n) = replicate(n, 0) uniquely selects tr = [0]
    // out of all 31 candidate lists of length 0..=4 at each state n in 0..=3.
    assert_eq!(rep.occ_unique_solutions_per_state, vec![1, 1, 1, 1]);

    // Negative controls on MonotoneHost and Sim validation:
    let two_sys = FiniteStepSystem {
        num_states: 2,
        num_events: 1,
        step_table: vec![vec![1], vec![0]],
    };
    // Lowering mu (1 -> 0) fails MonotoneHost.mono:
    assert_eq!(
        is_valid_monotone_host(&two_sys, &FiniteMonotoneHost { mu: vec![0, 1], core: vec![0, 0] }),
        Ok(false)
    );
    // Keeping mu (0 -> 0) while changing core (0 -> 1) fails MonotoneHost.keep:
    assert_eq!(
        is_valid_monotone_host(&two_sys, &FiniteMonotoneHost { mu: vec![0, 0], core: vec![0, 1] }),
        Ok(false)
    );
    // Non-commuting translation fails is_valid_sim:
    assert_eq!(
        is_valid_sim(
            &two_sys,
            &two_sys,
            &FiniteSim { enc: vec![0, 1], tr: vec![vec![vec![]], vec![vec![]]] }
        ),
        Ok(false)
    );

    // Sufficient-not-necessary witness for `RunInjectiveOnImage`:
    // 1-event source `s0 -> s1 -> s1`, target `0 -> 1 -> 2 -> 2`, fixed `enc = [0, 1]`.
    // Target is NOT run-injective from `enc(s1) = 1` (`run([0], 1) == 2 == run([0, 0], 1)`),
    // yet among all candidate event lists of length 0..=4 the commuting translation
    // `tr(s0, 0) = [0], tr(s1, 0) = []` is uniquely forced.
    let src_1ev = FiniteStepSystem {
        num_states: 2,
        num_events: 1,
        step_table: vec![vec![1], vec![1]],
    };
    let tgt_3st = FiniteStepSystem {
        num_states: 3,
        num_events: 1,
        step_table: vec![vec![1], vec![2], vec![2]],
    };
    assert_eq!(run_finite_sys(&tgt_3st, &[0], 1), Ok(2));
    assert_eq!(run_finite_sys(&tgt_3st, &[0, 0], 1), Ok(2));
    let mut valid_sims = Vec::new();
    for len0 in 0..=4usize {
        for len1 in 0..=4usize {
            let cand = FiniteSim {
                enc: vec![0, 1],
                tr: vec![vec![vec![0; len0]], vec![vec![0; len1]]],
            };
            if is_valid_sim(&src_1ev, &tgt_3st, &cand).expect("is_valid_sim 1ev") {
                valid_sims.push((len0, len1));
            }
        }
    }
    assert_eq!(valid_sims, vec![(1, 0)]);
}

#[test]
fn der14202_owe35_record_totals_homomorphism_and_coarseness_boundaries() {
    let summary = record_totals_census().expect("OWE-35 record-totals census");
    // 1 + 21 + 1533 + 3430 + 1 non-WF = 4,986 states and > 40,000 transitions across all 5 Step16 kinds.
    assert_eq!(summary.states_checked, 4_986);
    assert!(summary.transitions_checked >= 40_000);
    assert!(summary.add_term_steps > 0);
    assert!(summary.add_assertion_steps > 0);
    assert!(summary.remove_steps > 0);
    assert!(summary.restore_leftover_steps > 0);
    assert!(summary.identify_steps >= 20_000);

    // 100% preservation of potential, mass, aggregate Step homomorphism, unit potential step, and mass monotonicity.
    assert_eq!(summary.potential_mismatches, 0);
    assert_eq!(summary.mass_mismatches, 0);
    assert_eq!(summary.aggregate_step_failures, 0);
    assert_eq!(summary.step_potential_unit_failures, 0);
    assert_eq!(summary.mass_monotonicity_failures, 0);

    // Spot-check multi-atom collision under Identify at n = 3 (`glue_term(3, 0, 1, 2) == 1`):
    // Two distinct r-atoms `0 r 0` and `0 r 1` become two copies of `0 r 0` when `1` glues onto `0`,
    // keeping r = 2 so AggregateTotals steps `(3, 2, 0, 1) -> (2, 2, 0, 1)` (`Step.identify`),
    // whereas set-deduplicating atoms to `(2, 1, 0, 1)` is REJECTED by `is_aggregate_step`!
    assert_eq!(glue_term(3, 0, 1, 0), Ok(0));
    assert_eq!(glue_term(3, 0, 1, 1), Ok(0));
    assert_eq!(glue_term(3, 0, 1, 2), Ok(1));

    let collision_state = RSt16 {
        n: 3,
        atoms: vec![
            Atom16 { q: Rel16::R, x: 0, y: 0 },
            Atom16 { q: Rel16::R, x: 0, y: 1 },
        ],
        leftovers: vec![(2, 1)],
    };
    assert!(rst_is_wf(&collision_state));
    assert_eq!(rst_potential(&collision_state), Ok(7));
    assert_eq!(rst_mass(&collision_state), Ok(3));
    let tot_before = totals_of_rst(&collision_state).expect("totals before");
    assert_eq!(tot_before, AggregateTotals { n: 3, r: 2, s: 0, l: 1 });
    assert_eq!(totals_potential(&tot_before), Ok(7));
    assert_eq!(totals_mass(&tot_before), Ok(3));

    let steps = enabled_step16_transitions(&collision_state).expect("enabled steps");
    let ident_01 = steps
        .iter()
        .find(|(k, next)| {
            *k == Step16Kind::Identify
                && next.atoms
                    == vec![
                        Atom16 { q: Rel16::R, x: 0, y: 0 },
                        Atom16 { q: Rel16::R, x: 0, y: 0 },
                    ]
                && next.leftovers == vec![(1, 0)]
        })
        .expect("identify (0, 1) transition present");
    let tot_after = totals_of_rst(&ident_01.1).expect("totals after");
    assert_eq!(tot_after, AggregateTotals { n: 2, r: 2, s: 0, l: 1 });
    assert_eq!(is_aggregate_step(&tot_before, &tot_after), Ok(true));
    // Negative control: deduplicating colliding atoms `(2, 1, 0, 1)` is NOT an aggregate Step!
    assert_eq!(
        is_aggregate_step(&tot_before, &AggregateTotals { n: 2, r: 1, s: 0, l: 1 }),
        Ok(false)
    );

    // Converse boundary check: aggregate `Step` does NOT reflect back to `Step16` at n = 0 or n = 1!
    // 1) Aggregate `addR` from `(0, 0, 0, 0)` to `(0, 1, 0, 0)` holds in `Totals`, yet `empty16`
    //    has only 1 `Step16` transition (`AddTerm` -> `(1, 0, 0, 0)`).
    let empty16 = RSt16 { n: 0, atoms: vec![], leftovers: vec![] };
    assert_eq!(
        is_aggregate_step(
            &AggregateTotals { n: 0, r: 0, s: 0, l: 0 },
            &AggregateTotals { n: 0, r: 1, s: 0, l: 0 }
        ),
        Ok(true)
    );
    let empty_steps = enabled_step16_transitions(&empty16).expect("empty16 steps");
    assert_eq!(empty_steps.len(), 1);
    assert_eq!(totals_of_rst(&empty_steps[0].1), Ok(AggregateTotals { n: 1, r: 0, s: 0, l: 0 }));

    // 2) Aggregate `identify` from `(1, 0, 0, 0)` to `(0, 0, 0, 0)` holds in `Totals`, yet
    //    `oneTerm16` has zero `Step16::Identify` transitions (`u != v` needs `n >= 2`).
    let one_term16 = RSt16 { n: 1, atoms: vec![], leftovers: vec![] };
    assert_eq!(
        is_aggregate_step(
            &AggregateTotals { n: 1, r: 0, s: 0, l: 0 },
            &AggregateTotals { n: 0, r: 0, s: 0, l: 0 }
        ),
        Ok(true)
    );
    let one_steps = enabled_step16_transitions(&one_term16).expect("one_term16 steps");
    assert!(one_steps.iter().all(|(k, _)| *k != Step16Kind::Identify));
}

#[test]
fn explicit_refusal_paths_overflow_domain_and_invalid_models() {
    // 1. Checked arithmetic overflow refusals
    assert_eq!(ck_add(usize::MAX, 1, "add ovf"), Err(Refused::Overflow { op: "add ovf" }));
    assert_eq!(ck_sub(0, 1, "sub ovf"), Err(Refused::Overflow { op: "sub ovf" }));
    assert_eq!(ck_mul(usize::MAX, 2, "mul ovf"), Err(Refused::Overflow { op: "mul ovf" }));
    assert_eq!(ck_div(7, 0, "div zero"), Err(Refused::Overflow { op: "div zero" }));
    assert_eq!(ck_rem(7, 0, "rem zero"), Err(Refused::Overflow { op: "rem zero" }));
    assert_eq!(ck_pow(usize::MAX, 2, "pow ovf"), Err(Refused::Overflow { op: "pow ovf" }));
    assert_eq!(ck_shl_u32(1, 32, "shl ovf"), Err(Refused::Overflow { op: "shl ovf" }));
    assert_eq!(ck_shr_u32(1, 32, "shr ovf"), Err(Refused::Overflow { op: "shr ovf" }));
    assert_eq!(ck_factorial(30), Err(Refused::Overflow { op: "ck_factorial mul" }));
    assert_eq!(ck_usize_from_u32(11, "u32->usize"), Ok(11));
    if usize::BITS > 32 {
        assert_eq!(ck_u32(usize::MAX, "u32 cast ovf"), Err(Refused::Overflow { op: "u32 cast ovf" }));
    }

    // Deep Prod tower over Floor(2) overflows `usize` cleanly via `Refused::Overflow`:
    let mut tower = UCode::Floor(2);
    for _ in 0..3 {
        tower = ucode_prod(tower.clone(), tower).expect("small tower");
    }
    // tower has card 2^8 = 256 -> ucode_arrow(Floor(8), tower) has 256^8 = 2^64 -> overflows 64-bit usize!
    let huge_pi = UCode::Pi {
        domain: Box::new(UCode::Floor(8)),
        fibres: vec![tower; 8],
    };
    assert_eq!(eval_ucode_card(&huge_pi), Err(Refused::Overflow { op: "eval_ucode_card Pi" }));

    // 2. DomainBound refusals across all 3 Stage 2 components
    assert_eq!(
        eval_ucode_card(&UCode::Floor(65)),
        Err(Refused::DomainBound { param: "floor_card", given: 65, max: 64 })
    );
    assert_eq!(
        eval_ucode_witnesses(&UCode::Floor(9)),
        Err(Refused::DomainBound { param: "floor_card", given: 9, max: 8 })
    );
    assert_eq!(
        eval_ucode_card(&UCode::W {
            shape: Box::new(UCode::Unit),
            arities: vec![UCode::Empty],
            depth_bound: 7,
        }),
        Err(Refused::DomainBound { param: "depth_bound", given: 7, max: 6 })
    );
    assert_eq!(
        bijection_count(7, 7),
        Err(Refused::DomainBound { param: "m", given: 7, max: 6 })
    );
    assert_eq!(
        wtree_from_usize(9, 8),
        Err(Refused::DomainBound { param: "n", given: 9, max: 8 })
    );
    let tree5 = wtree_from_usize(5, 8).expect("depth 5 tree");
    assert_eq!(
        wtree_to_usize(&tree5, 4),
        Err(Refused::DomainBound { param: "tree_depth", given: 5, max: 4 })
    );
    assert_eq!(
        audit_wtree_peano_and_addition(11),
        Err(Refused::DomainBound { param: "max_depth", given: 11, max: 10 })
    );
    assert_eq!(
        cyclic_two_state_solutions(0, &[0; 9]),
        Err(Refused::DomainBound { param: "target_size", given: 9, max: 8 })
    );
    assert_eq!(
        enabled_step16_transitions(&RSt16 { n: 7, atoms: vec![], leftovers: vec![] }),
        Err(Refused::DomainBound { param: "n", given: 7, max: 6 })
    );
    assert_eq!(
        discrete_equiv_table(17),
        Err(Refused::DomainBound { param: "n", given: 17, max: 16 })
    );
    assert_eq!(
        coarse_equiv_table(17),
        Err(Refused::DomainBound { param: "n", given: 17, max: 16 })
    );

    // 3. InvalidModel structural & equivalence-relation refusals
    assert_eq!(
        eval_ucode_card(&UCode::Sigma {
            base: Box::new(UCode::Floor(2)),
            fibres: vec![UCode::Unit],
        }),
        Err(Refused::InvalidModel {
            reason: "Sigma fibres length must match El(base) cardinality"
        })
    );
    assert_eq!(
        eval_ucode_card(&UCode::Subtype {
            base: Box::new(UCode::Floor(2)),
            predicate: vec![true],
        }),
        Err(Refused::InvalidModel {
            reason: "Subtype predicate length must match El(base) cardinality"
        })
    );
    // Non-reflexive, non-symmetric, and non-transitive Quot tables rejected:
    assert_eq!(
        quotient_representatives(2, &[vec![false, false], vec![false, true]]),
        Err(Refused::InvalidModel { reason: "Quot table is not reflexive" })
    );
    assert_eq!(
        quotient_representatives(2, &[vec![true, true], vec![false, true]]),
        Err(Refused::InvalidModel { reason: "Quot table is not symmetric" })
    );
    assert_eq!(
        quotient_representatives(
            3,
            &[
                vec![true, true, false],
                vec![true, true, true],
                vec![false, true, true],
            ]
        ),
        Err(Refused::InvalidModel { reason: "Quot table is not transitive" })
    );

    // Host/Sim vector shape mismatches are refused even on empty event histories:
    let sys2 = FiniteStepSystem {
        num_states: 2,
        num_events: 1,
        step_table: vec![vec![1], vec![1]],
    };
    let wide_host = FiniteMonotoneHost {
        mu: vec![0, 1],
        core: vec![10, 20, 30],
    };
    assert_eq!(
        trace_visited_cores(&sys2, &wide_host, &[], 0),
        Err(Refused::InvalidModel { reason: "MonotoneHost vector length mismatch" })
    );
    let ragged_sim = FiniteSim {
        enc: vec![0, 1],
        tr: vec![vec![vec![]], vec![vec![], vec![]]],
    };
    assert_eq!(
        translate_history(&sys2, &ragged_sim, 0, &[]),
        Err(Refused::InvalidModel { reason: "FiniteSim tr event length mismatch" })
    );
    assert_eq!(
        ck_shl_u32(0x8000_0000, 1, "review probe"),
        Err(Refused::Overflow { op: "review probe" })
    );
}
