//! Finite checks for Stage 7 (`DER-14700`, `DER-14701`, `DER-14702`, `DER-14703`),
//! Rust module `omega_codex_kernels::spine::information::relativity_stage7`.
//!
//! Scope: exact `6,561`-matrix integer 1+1 cone-keeping vs interval-preserving census,
//! `quad11` calibration, and `dilate(2)` / `t^4 - x^4` countermodels (`OWE-10600`),
//! `14,400`-pair `S_5` and `SO(4, Z)` `foldTurn4` commutator curvature vs abelian
//! shadow censuses plus `OWE-10707` shared vs independent relabelling, scalar vs
//! two-component spinor step-graph `H^1(G; Z)` cycle ranks and quadratic norm keeping
//! (`OWE-10601`), dyadic dual `Thread` group laws up to `n = 16` and `M = 1..=16`
//! 2-adic vs discrete modular character censuses (`OWE-47`), typed [`Refused`] paths,
//! and zero floats.

use omega_codex_kernels::spine::information::cohomology_stage5::{
    analyze_graph_cohomology, eval_h1_chord_class, solve_exact_potential, GraphLink, WalkStep,
};
use omega_codex_kernels::spine::information::relativity_stage7::{
    audit_cone_interval_countermodels, audit_scalar_vs_spinor_walks, build_bounded_rational_axis,
    build_det_shift_step_graph, build_spinor_diamond_graph, build_spinor_forward_cone_graph,
    build_spinor_full_step_graph, build_square_plaquette_frame_graph, checked_sym_range_i64,
    ck_abs_i128, ck_abs_i64, ck_add, ck_add_i128, ck_add_i64, ck_add_u64, ck_div, ck_div_i128,
    ck_div_i64, ck_gcd_i128, ck_gcd_i64, ck_i128_from_i64, ck_i128_from_u64, ck_i128_from_usize,
    ck_i64_from_i128, ck_i64_from_u64, ck_i64_from_usize, ck_mul, ck_mul_i128, ck_mul_i64,
    ck_mul_u64, ck_neg_i128, ck_neg_i64, ck_pow2_u64, ck_rem, ck_rem_euclid_i128,
    ck_rem_euclid_i64, ck_rem_i128, ck_rem_i64, ck_rem_u64, ck_shl_usize, ck_shr_usize, ck_sub,
    ck_sub_i128, ck_sub_i64, ck_sub_u64, ck_u32, ck_u64_from_i128, ck_u64_from_i64,
    ck_u64_from_usize, ck_u8_from_usize, ck_usize_from_i128, ck_usize_from_i64, ck_usize_from_u64,
    ck_usize_from_u8, enumerate_affine_perms_mod_prime, eval_mod_char,
    is_two_adic_continuous_mod_char, run_cone_matrix_6561_census, run_fold_turn4_plaquette_census,
    run_mod_char_census, run_quad11_calibration_census, run_s5_plaquette_14400_census,
    standard_basis_v4, two_part_of_positive, verify_dyadic_thread_group_and_third, CheckedGaussInt,
    CheckedRat, DyadicThreadPrefix, FinitePerm, FrameGraph, IntMat2, IntOp4, Refused,
    TwoCompSpinorState, V4Vec, MAX_CHAR_DYADIC_EXP, MAX_CHAR_MODULUS, MAX_CONE_MATRIX_BOUND,
    MAX_DYADIC_LEVEL, MAX_PERM_DEGREE, MAX_QUAD11_COEFF_BOUND, MAX_RAT_DEN_BOUND, MAX_RAT_NUM_BOUND,
    MAX_WALK_MODULUS, MAX_WALK_STEPS,
};

#[test]
fn der14700_cone_matrix_6561_census_quad11_and_countermodels() {
    let census = run_cone_matrix_6561_census(4, 4, 3).expect("6561 cone matrix census");
    assert_eq!(census.total_matrices, 6_561);
    assert_eq!(census.test_displacement_count, 361);

    // Forward null-ray preservation M(1, +-1) in NullCone (four linear branches, 17^2 = 289)
    // vs two-branch conformal/anti-conformal form (81 + 81 - 1 = 161)
    // vs exact NullCone(M v) <=> NullCone(v) (2 * (81 - 17) = 128).
    assert_eq!(census.forward_null_ray_count, 289);
    assert_eq!(census.forward_null_algebraic_matches, 6_561);
    assert_eq!(census.two_branch_form_count, 161);
    assert_eq!(census.null_cone_iff_count, 128);
    assert_eq!(census.null_cone_iff_algebraic_matches, 6_561);

    // Orthochronous conformal Lorentz group CO+(1, 1) in [-4, 4]^4:
    // a in 1..=4, |b| < a gives 1 + 3 + 5 + 7 = 16 pairs, doubled by spatial flip -> 32.
    assert_eq!(census.co_plus_11_count, 32);
    assert_eq!(census.proper_conformal_count, 16);
    assert_eq!(census.flipped_conformal_count, 16);
    assert_eq!(census.future_causal_iff_only_count, 32);
    assert_eq!(census.null_and_future_iff_algebraic_matches, 6_561);
    assert_eq!(census.future_only_iff_algebraic_matches, 6_561);
    assert_eq!(census.co_plus_11_survivors.len(), 32);
    assert!(census.co_plus_11_survivors.contains(&(2, 0, 0, 2)));
    assert!(census.co_plus_11_survivors.contains(&(2, 1, 1, 2)));
    assert!(census.co_plus_11_survivors.contains(&(2, 1, -1, -2)));

    // Interval preservation forces a^2 - b^2 == 1: 2 orthochronous integer matrices O+(1, 1)
    // and 4 full integer matrices O(1, 1).
    assert_eq!(census.o_plus_11_interval_count, 2);
    assert_eq!(census.o_11_interval_count, 4);
    assert_eq!(census.interval_iff_algebraic_matches, 6_561);
    assert_eq!(
        census.o_plus_11_survivors,
        vec![(1, 0, 0, -1), (1, 0, 0, 1)]
    );
    assert_eq!(
        census.o_11_survivors,
        vec![(-1, 0, 0, -1), (-1, 0, 0, 1), (1, 0, 0, -1), (1, 0, 0, 1)]
    );

    // Degenerate rank-1 matrix [[1, 0], [1, 0]] maps (1, +-1) onto NullCone yet fails NullCone iff.
    let rank1_null = IntMat2 {
        a: 1,
        b: 0,
        c: 1,
        d: 0,
    };
    assert_eq!(rank1_null.is_four_branch_forward_null(), Ok(true));
    assert_eq!(rank1_null.is_two_branch_form(), Ok(false));
    assert_eq!(rank1_null.is_algebraic_null_iff(), Ok(false));
    assert_eq!(rank1_null.det(), Ok(0));

    // Quadratic interval calibration quad11(A, B, C)(t, x) = A t^2 + 2 B t x + C x^2 on [-4, 4]^3.
    let quad11 = run_quad11_calibration_census(4).expect("quad11 calibration census");
    assert_eq!(quad11.total_forms, 729);
    assert_eq!(quad11.null_vanishing_count, 9);
    assert_eq!(quad11.null_algebraic_matches, 729);
    assert_eq!(quad11.calibrated_survivors, vec![(1, 0, -1)]);

    // Countermodels: dilate(2) and quarticConeReadout(t, x) = t^4 - x^4 vs boosts (5/3, 4/3) and (5/4, 3/4).
    let cm = audit_cone_interval_countermodels(4, 3).expect("cone interval countermodels");
    assert_eq!(cm.grid_points_checked, 361);
    assert_eq!(cm.dilate2_cone_matches, 361);
    assert_eq!(cm.dilate2_null_matches, 361);
    assert_eq!(
        cm.dilate2_interval_at_1_0,
        CheckedRat::from_i64(4).expect("4")
    );
    assert_eq!(
        cm.dilate2_interval_at_1_2,
        CheckedRat::from_i64(-12).expect("-12")
    );
    assert_eq!(cm.quartic_cone_matches, 361);
    assert_eq!(cm.quartic_null_matches, 361);
    assert!(cm.boost_5_3_4_3_normalized);
    assert_eq!(cm.boost_5_3_4_3_interval_at_1_0, CheckedRat::one());
    assert_eq!(
        cm.boost_5_3_4_3_quartic_at_1_0,
        CheckedRat::new(369, 81).expect("369/81 == 41/9")
    );
    assert_eq!(cm.boost_5_3_4_3_quartic_at_1_0.num(), 41);
    assert_eq!(cm.boost_5_3_4_3_quartic_at_1_0.den(), 9);
    assert_ne!(cm.boost_5_3_4_3_quartic_at_1_0, CheckedRat::one());

    assert!(cm.boost_5_4_3_4_normalized);
    assert_eq!(cm.boost_5_4_3_4_interval_at_1_0, CheckedRat::one());
    assert_eq!(
        cm.boost_5_4_3_4_quartic_at_1_0,
        CheckedRat::new(544, 256).expect("544/256 == 17/8")
    );
    assert_eq!(cm.boost_5_4_3_4_quartic_at_1_0.num(), 17);
    assert_eq!(cm.boost_5_4_3_4_quartic_at_1_0.den(), 8);
}

#[test]
fn der14701_nonabelian_s5_14400_and_fold_turn4_plaquette_censuses() {
    let s5 = run_s5_plaquette_14400_census().expect("S_5 14,400 plaquette census");
    assert_eq!(s5.group_order, 120);
    assert_eq!(s5.total_pairs, 14_400);
    // 7 conjugacy classes in S_5 -> 7 * 120 = 840 commuting pairs, 13,560 curved pairs.
    assert_eq!(s5.flat_commuting_pairs, 840);
    assert_eq!(s5.curved_noncommuting_pairs, 13_560);
    assert_eq!(s5.even_commutator_count, 14_400);
    assert_eq!(s5.zero_int_shadow_count, 14_400);
    assert_eq!(s5.distinct_commutator_count, 60);
    assert_eq!(s5.alternating_group_order, 60);
    // [(0 1), z5Witness] = [1, 2, 0, 3, 4] = 3-cycle (0 1 2) in A_5; note swap01 is non-affine
    // on Z/5, while affine affShift1 and affFlip01 also yield nontrivial A_5 commutators.
    assert!(!s5.swap01_is_affine);
    assert!(!s5.z5witness_is_affine);
    assert_eq!(s5.swap01_z5witness_commutator, vec![1, 2, 0, 3, 4]);
    assert!(s5.aff_shift1_is_affine);
    assert_eq!(s5.aff_shift1_z5witness_commutator, vec![2, 0, 1, 3, 4]);
    assert!(s5.aff_flip01_is_affine);
    assert_eq!(s5.aff_flip01_z5witness_commutator, vec![4, 2, 1, 3, 0]);
    assert_eq!(s5.gauge_conjugacy_verified_pairs, 24);
    // Matched OWE-10707 relabelling gives 2 double cosets [20, 100] and 0 / 120 shared-sigma
    // plaq matches to q * x * u mod 5; independent relabelling collapses all 120 to 1 class.
    assert_eq!(s5.affine_subgroup_order, 20);
    assert_eq!(s5.matched_relabel_double_coset_count, 2);
    assert_eq!(s5.matched_relabel_class_sizes, vec![20, 100]);
    assert_eq!(s5.shared_sigma_plaq_trivial_survivors, 0);
    assert_eq!(s5.independent_relabel_class_count, 1);

    // Explicit witness plaquette check: nonabelian holonomy != id while H1Class == [0].
    let swap01 = FinitePerm::from_images(vec![1, 0, 2, 3, 4]).expect("swap01");
    let z5_wit = FinitePerm::from_images(vec![0, 2, 1, 3, 4]).expect("z5Witness");
    assert_eq!(swap01.sign_parity_bit(), Ok(1));
    assert_eq!(z5_wit.sign_parity_bit(), Ok(1));
    let (fg, loop_walk) = build_square_plaquette_frame_graph(&swap01, &z5_wit, 5, -3)
        .expect("witness square plaquette");
    let hol = fg.walk_holonomy(0, 0, &loop_walk).expect("holonomy");
    assert_eq!(hol.is_identity(), Ok(false));
    assert_eq!(hol.sign_parity_bit(), Ok(0));
    assert_eq!(hol.fixed_point_count(), Ok(2));
    let coh = analyze_graph_cohomology(fg.graph()).expect("plaquette cohomology");
    assert_eq!(coh.b0, 1);
    assert_eq!(coh.b1, 1);
    let fg_cochain = fg.graph().default_cochain1().expect("fg cochain");
    assert_eq!(
        eval_h1_chord_class(fg.graph(), &coh, &fg_cochain),
        Ok(vec![0])
    );

    // 4D foldTurn4 intersecting-hinge plaquette census in SO(4, Z).
    let fold4 = run_fold_turn4_plaquette_census().expect("foldTurn4 census");
    assert_eq!(fold4.orthogonal_axis_pairs, 48);
    assert_eq!(fold4.positive_first_axis_pairs, 24);
    assert_eq!(fold4.distinct_quarter_turn_ops, 12);
    assert!(fold4.all_ops_so4_verified);
    assert_eq!(fold4.axis_pair_plaquettes, 2_304);
    assert_eq!(fold4.axis_pair_flat, 768);
    assert_eq!(fold4.axis_pair_curved, 1_536);
    assert_eq!(fold4.positive_first_plaquettes, 576);
    assert_eq!(fold4.positive_first_flat, 192);
    assert_eq!(fold4.positive_first_curved, 384);
    assert_eq!(fold4.operator_pair_plaquettes, 144);
    assert_eq!(fold4.operator_pair_flat, 48);
    assert_eq!(fold4.operator_pair_curved, 96);
    assert!(fold4.all_curved_commutators_order3_so4);

    let [e0, e1, e2, e3] = standard_basis_v4();
    assert_eq!(
        fold4.fold01_fold02_commutator_cols,
        [
            e2.neg().expect("-e2"),
            e0.neg().expect("-e0"),
            e1,
            e3,
        ]
    );
    assert_ne!(fold4.fold01_fold02_commutator_cols[1], e1);
}

#[test]
fn der14702_scalar_vs_spinor_walk_step_graph_cohomology_and_norm() {
    let rows = audit_scalar_vs_spinor_walks().expect("scalar vs spinor walk audit");
    assert_eq!(rows.len(), 12);

    for row in &rows {
        let p = row.modulus;
        let t = row.steps;
        assert_eq!(row.scalar_places, (t + 1) * p);
        assert_eq!(row.scalar_links, t * p);
        assert_eq!(row.scalar_b0, p);
        assert_eq!(row.scalar_b1, 0);
        assert!(row.scalar_exact);

        assert_eq!(row.spinor_full_places, (t + 1) * p);
        assert_eq!(row.spinor_full_links, 2 * t * p);
        assert_eq!(row.spinor_full_b0, 1);
        assert_eq!(row.spinor_full_b1, (t - 1) * p + 1);

        assert_eq!(row.spinor_cone_places, (t + 1) * (t + 2) / 2);
        assert_eq!(row.spinor_cone_links, t * (t + 1));
        assert_eq!(row.spinor_cone_b0, 1);
        assert_eq!(row.spinor_cone_b1, t * (t - 1) / 2);

        assert_eq!(row.hadamard_quad_weight, 1i128 << t);
        assert_eq!(row.pythagorean_quad_weight, 25i128.pow(t as u32));
        if t >= 2 {
            assert!(row.spinor_full_b1 > 0);
            assert!(row.spinor_cone_b1 > 0);
            assert!(row.hadamard_occupied_sites >= 3);
        }
    }

    // Also check stay (shift = 0) and backward shift (shift = -1) scalar step graphs have b1 == 0.
    for &p in &[5usize, 7usize] {
        for &shift in &[-1i64, 0i64, 1i64] {
            for steps in 1..=4 {
                let g = build_det_shift_step_graph(p, steps, shift, 5).expect("det shift graph");
                let coh = analyze_graph_cohomology(&g).expect("det shift coh");
                assert_eq!(coh.b0, p);
                assert_eq!(coh.b1, 0);
            }
        }
    }

    // Explicit T = 3 interference profile on Z/7 and Z/11: weights [1, 5, 1, 1] summing to 8 = 2^3,
    // plus Pythagorean (3, 4) coin walk preserving 25^T weight.
    let mut s7 = TwoCompSpinorState::delta_up(7, 0).expect("delta_up p=7");
    let mut p7 = TwoCompSpinorState::delta_up(7, 0).expect("pyth delta_up p=7");
    let expected_occ = [1usize, 2, 3, 4];
    let expected_pyth = [1i128, 25, 625, 15_625];
    for step in 0..4 {
        assert_eq!(s7.occupied_site_count(), Ok(expected_occ[step]));
        assert_eq!(p7.total_quad_weight(), Ok(expected_pyth[step]));
        if step == 3 {
            assert_eq!(s7.site_quad_weight(4), Ok(1)); // x = -3 mod 7
            assert_eq!(s7.site_quad_weight(6), Ok(5)); // x = -1 mod 7 (constructive interference!)
            assert_eq!(s7.site_quad_weight(1), Ok(1)); // x = +1 mod 7 (destructive on d-branch!)
            assert_eq!(s7.site_quad_weight(3), Ok(1)); // x = +3 mod 7
        }
        s7 = s7.hadamard_step().expect("hadamard step");
        p7 = p7.pythagorean_345_step().expect("pyth step");
    }
    assert_eq!(s7.total_quad_weight(), Ok(16));
    assert_eq!(p7.total_quad_weight(), Ok(390_625));

    // Spinor 2-step diamond graph (n = 4, m = 4, b0 = 1, b1 = 1) with nonzero H1Class.
    let diamond = build_spinor_diamond_graph(0, 1).expect("spinor diamond");
    let d_coh = analyze_graph_cohomology(&diamond).expect("diamond coh");
    assert_eq!(d_coh.b0, 1);
    assert_eq!(d_coh.b1, 1);
    // Asymmetric link tally [1, 0, 0, 0] around the diamond has nonzero cycle tally.
    let nonexact_w = vec![1i128, 0, 0, 0];
    let h1_coords = eval_h1_chord_class(&diamond, &d_coh, &nonexact_w).expect("diamond h1");
    assert_eq!(h1_coords.len(), 1);
    assert_eq!(h1_coords[0].abs(), 1);
    assert!(matches!(
        solve_exact_potential(&diamond, &d_coh, &nonexact_w),
        Err(omega_codex_kernels::spine::information::cohomology_stage5::Refused::NonExactCochain { .. })
    ));
}

#[test]
fn der14703_dyadic_thread_group_and_mod_char_1_to_16_census() {
    let audit = verify_dyadic_thread_group_and_third(16, 16).expect("dyadic thread audit");
    assert_eq!(audit.max_n, 16);
    assert_eq!(audit.third_at_max_n, 43_691);
    assert_eq!(audit.third_spec_levels_verified, 17);
    assert!(audit.three_times_third_equals_one_thread);
    assert_eq!(audit.prefix_natural_matches, 17);
    assert_eq!(audit.int_hom_pairs_verified, 1_089);
    assert_eq!(audit.int_injective_pairs_verified, 1_089);

    let third = DyadicThreadPrefix::third(16).expect("third(16)");
    assert_eq!(
        third.levels(),
        &[
            0, 1, 3, 3, 11, 11, 43, 43, 171, 171, 683, 683, 2_731, 2_731, 10_923, 10_923, 43_691
        ]
    );
    for m in -256i64..=256i64 {
        let int_t = DyadicThreadPrefix::from_int(m, 16).expect("int_t");
        assert_ne!(int_t, third);
    }

    let chars = run_mod_char_census(16, 16).expect("mod char census 1..=16");
    assert_eq!(chars.rows.len(), 16);
    assert_eq!(chars.two_part_formula_matches, 16);
    assert_eq!(chars.total_discrete_chars, 136);
    assert_eq!(chars.total_two_adic_chars, 48);
    assert_eq!(chars.total_discrete_only_chars, 88);
    assert!(chars.odd_moduli_all_trivial);
    assert!(chars.mod3_generator_discrete_valid);
    assert!(!chars.mod3_generator_two_adic);

    let expected_two_adic: [usize; 16] = [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 16];
    for (idx, row) in chars.rows.iter().enumerate() {
        let m = idx + 1;
        assert_eq!(row.modulus, m);
        assert_eq!(row.discrete_count, m);
        assert_eq!(row.two_adic_count, expected_two_adic[idx]);
        assert_eq!(row.expected_two_part, expected_two_adic[idx]);
        assert_eq!(row.discrete_only_count, m - expected_two_adic[idx]);
    }
}

#[test]
fn stage7_checked_arithmetic_and_model_refusal_paths() {
    // 1. Checked scalar arithmetic overflow / division-by-zero / conversion refusals.
    assert!(matches!(ck_add(usize::MAX, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_sub(0, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_mul(usize::MAX, 2, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_div(5, 0, "div0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem(5, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_shl_usize(1, 128, "shl"), Err(Refused::Overflow { .. })));
    assert_eq!(
        ck_shl_usize(1usize << (usize::BITS - 1), 1, "shl_hi"),
        Err(Refused::Overflow { op: "shl_hi" })
    );
    assert_eq!(
        ck_shl_usize(usize::MAX, 1, "shl_max"),
        Err(Refused::Overflow { op: "shl_max" })
    );
    assert_eq!(ck_shl_usize(0, 7, "shl_zero"), Ok(0));
    assert!(matches!(ck_shr_usize(1, 128, "shr"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_u32(usize::MAX, "u32"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_u8_from_usize(256, "u8"), Err(Refused::Overflow { .. })));
    assert_eq!(ck_usize_from_u8(7, "u8->usize"), Ok(7));
    assert!(matches!(ck_usize_from_i64(-1, "neg"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_u64_from_i64(-1, "neg"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_i64_from_u64(u64::MAX, "u64->i64"), Err(Refused::Overflow { .. })));
    assert_eq!(ck_u64_from_usize(9, "usize->u64"), Ok(9));
    assert_eq!(ck_usize_from_u64(9, "u64->usize"), Ok(9));
    assert_eq!(ck_i64_from_usize(9, "usize->i64"), Ok(9));
    assert_eq!(ck_i128_from_usize(9, "usize->i128"), Ok(9));
    assert_eq!(ck_i128_from_i64(-9, "i64->i128"), Ok(-9));
    assert_eq!(ck_i128_from_u64(9, "u64->i128"), Ok(9));
    assert!(matches!(ck_i64_from_i128(i128::MAX, "i128->i64"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_u64_from_i128(-1, "i128->u64"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_usize_from_i128(-1, "i128->usize"), Err(Refused::Overflow { .. })));

    assert!(matches!(ck_add_i64(i64::MAX, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_sub_i64(i64::MIN, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_mul_i64(i64::MAX, 2, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_div_i64(1, 0, "div0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem_i64(1, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem_euclid_i64(1, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_neg_i64(i64::MIN, "neg"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_abs_i64(i64::MIN, "abs"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_gcd_i64(i64::MIN, 2, "gcd"), Err(Refused::Overflow { .. })));

    assert!(matches!(ck_add_u64(u64::MAX, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_sub_u64(0, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_mul_u64(u64::MAX, 2, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem_u64(5, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_pow2_u64(64, "pow2"), Err(Refused::Overflow { .. })));

    assert!(matches!(ck_add_i128(i128::MAX, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_sub_i128(i128::MIN, 1, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_mul_i128(i128::MAX, 2, "ovf"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_div_i128(1, 0, "div0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem_i128(1, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_rem_euclid_i128(1, 0, "rem0"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_neg_i128(i128::MIN, "neg"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_abs_i128(i128::MIN, "abs"), Err(Refused::Overflow { .. })));
    assert!(matches!(ck_gcd_i128(i128::MIN, 2, "gcd"), Err(Refused::Overflow { .. })));

    // 2. DomainBound and InvalidModel refusals across Stage 7 kernels.
    assert!(matches!(
        checked_sym_range_i64(-1, "b", 4),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        run_cone_matrix_6561_census(MAX_CONE_MATRIX_BOUND + 1, 2, 1),
        Err(Refused::DomainBound { param: "entry_bound", .. })
    ));
    assert!(matches!(
        run_cone_matrix_6561_census(1, MAX_RAT_NUM_BOUND + 1, 1),
        Err(Refused::DomainBound { param: "num_bound", .. })
    ));
    assert!(matches!(
        run_cone_matrix_6561_census(1, 1, MAX_RAT_DEN_BOUND + 1),
        Err(Refused::DomainBound { param: "max_den", .. })
    ));
    assert!(matches!(
        run_quad11_calibration_census(MAX_QUAD11_COEFF_BOUND + 1),
        Err(Refused::DomainBound { param: "coeff_bound", .. })
    ));
    assert!(matches!(
        CheckedRat::new(1, 0),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        CheckedRat::one().div(CheckedRat::zero()),
        Err(Refused::InvalidModel { .. })
    ));
    assert_eq!(
        CheckedRat::new(-6, -9),
        Ok(CheckedRat::new(2, 3).expect("2/3"))
    );
    assert_eq!(
        CheckedRat::new(1, 3).expect("1/3").lt_checked(CheckedRat::new(1, 2).expect("1/2")),
        Ok(true)
    );
    let axis = build_bounded_rational_axis(2, 3).expect("bounded rational axis");
    for pair in axis.windows(2) {
        assert_eq!(
            pair[0].lt_checked(pair[1]),
            Ok(true),
            "rational axis must be strictly increasing in numerical order: {:?} vs {:?}",
            pair[0],
            pair[1]
        );
    }

    assert!(matches!(
        FinitePerm::identity(0),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        FinitePerm::identity(MAX_PERM_DEGREE + 1),
        Err(Refused::DomainBound { param: "perm_degree", .. })
    ));
    assert!(matches!(
        FinitePerm::from_images(vec![0, 0]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        FinitePerm::from_images(vec![0, 5]),
        Err(Refused::InvalidModel { .. })
    ));
    let id2 = FinitePerm::identity(2).expect("id2");
    let id3 = FinitePerm::identity(3).expect("id3");
    assert!(matches!(id2.trans(&id3), Err(Refused::InvalidModel { .. })));

    let g1 = omega_codex_kernels::spine::information::cohomology_stage5::DirectedGraph::new_checked(
        2,
        vec![GraphLink {
            src: 0,
            tgt: 1,
            tally: 1,
        }],
    )
    .expect("g1");
    assert!(matches!(
        FrameGraph::new(g1.clone(), 2, vec![]),
        Err(Refused::InvalidModel { .. })
    ));
    let fg1 = FrameGraph::new(g1, 2, vec![id2.clone()]).expect("fg1");
    assert_eq!(fg1.fiber_degree(), 2);
    assert_eq!(fg1.step_perms().len(), 1);
    assert_eq!(fg1.validate_checked(), Ok(()));
    assert!(matches!(
        enumerate_affine_perms_mod_prime(4),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        enumerate_affine_perms_mod_prime(6),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        fg1.walk_holonomy(
            1,
            0,
            &[WalkStep {
                link_idx: 0,
                forward: true
            }]
        ),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        fg1.gauge_transform(&[id2]),
        Err(Refused::InvalidModel { .. })
    ));

    let zero_op4 = IntOp4 {
        cols: [V4Vec {
            w: 0,
            x: 0,
            y: 0,
            z: 0,
        }; 4],
    };
    assert!(matches!(
        zero_op4.commutator_orthogonal(IntOp4::identity()),
        Err(Refused::InvalidModel { .. })
    ));

    assert!(matches!(
        build_det_shift_step_graph(0, 1, 1, 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        build_det_shift_step_graph(MAX_WALK_MODULUS + 1, 1, 1, 1),
        Err(Refused::DomainBound { param: "walk_modulus_p", .. })
    ));
    assert!(matches!(
        build_spinor_full_step_graph(5, MAX_WALK_STEPS + 1, 1, 1),
        Err(Refused::DomainBound { param: "walk_steps", .. })
    ));
    assert!(matches!(
        build_spinor_forward_cone_graph(5, 0, 1, 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        TwoCompSpinorState::delta_up(5, 5),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        TwoCompSpinorState::new_checked(5, vec![CheckedGaussInt::ZERO; 5], vec![CheckedGaussInt::ZERO; 4]),
        Err(Refused::InvalidModel { .. })
    ));
    let sp5 = TwoCompSpinorState::delta_up(5, 0).expect("sp5");
    assert_eq!(sp5.modulus(), 5);
    assert_eq!(sp5.up().len(), 5);
    assert_eq!(sp5.down().len(), 5);
    assert_eq!(sp5.validate_checked(), Ok(()));

    assert!(matches!(
        DyadicThreadPrefix::from_levels(vec![]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        DyadicThreadPrefix::from_levels(vec![0, 2]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        DyadicThreadPrefix::from_levels(vec![0, 1, 2]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        DyadicThreadPrefix::third(MAX_DYADIC_LEVEL + 1),
        Err(Refused::DomainBound { param: "max_dyadic_level", .. })
    ));
    let t2 = DyadicThreadPrefix::zero(2).expect("t2");
    let t3 = DyadicThreadPrefix::zero(3).expect("t3");
    assert!(matches!(t2.add(&t3), Err(Refused::InvalidModel { .. })));

    assert!(matches!(
        two_part_of_positive(0),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        eval_mod_char(3, 3, 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        is_two_adic_continuous_mod_char(3, 1, MAX_CHAR_DYADIC_EXP + 1),
        Err(Refused::DomainBound { param: "max_dyadic_exp", .. })
    ));
    assert!(matches!(
        is_two_adic_continuous_mod_char(MAX_CHAR_MODULUS + 1, 1, 5),
        Err(Refused::DomainBound { param: "char_modulus", .. })
    ));
    assert!(matches!(
        is_two_adic_continuous_mod_char(16, 1, 3),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        run_mod_char_census(16, 3),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        run_mod_char_census(MAX_CHAR_MODULUS + 1, 4),
        Err(Refused::DomainBound { param: "max_modulus", .. })
    ));
}
