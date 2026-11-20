//! Finite checks for Stage 6 (`DER-14600`, `DER-14601`, `DER-14602`, `DER-14603`),
//! Rust module `omega_codex_kernels::spine::information::quantum_stage6`.
//!
//! Scope: exact `729`-form integer binary quadratic census and `TwoMoves` `L1`
//! countermodels (`OWE-10304`, `OWE-15`, `OWE-14`, `DER-13001`), Gaussian-integer
//! `Mat 2` and `Mat 3` diagonal retraction and Born readout non-redundancy
//! (`OWE-10306`), time-sliced step-graph `H^1(G; Z)` holonomy and cyclotomic
//! middle sums (`DER-347`, `DER-14500`), exhaustive `Z/2` classical zero-class
//! retractions across Mermin-Peres, GHZ, and Specker (`DER-116`, `DER-14501`),
//! typed [`Refused`] paths, and zero floats.

use omega_codex_kernels::spine::information::cohomology_stage5::{
    analyze_graph_cohomology, solve_exact_potential, z2_fixture_four_context_even_control,
    z2_fixture_ghz, z2_fixture_mermin_peres, z2_fixture_specker_triangle,
    z2_fixture_three_context_path_control, Z2CechSystem,
};
use omega_codex_kernels::spine::information::quantum_stage6::{
    audit_candidate_readouts, audit_quadratic_path_holonomy, build_quad_diamond_graph,
    build_quad_middle_graph, build_time_sliced_lattice_graph, check_l1_probe_indep_grid,
    checked_sym_range_i64, ck_abs_i128, ck_abs_i64, ck_add, ck_add_i128, ck_add_i64, ck_div,
    ck_div_i128, ck_div_i64, ck_gcd_i64, ck_i128_from_i64, ck_i128_from_usize, ck_i64_from_i128,
    ck_i64_from_usize, ck_mul, ck_mul_i128, ck_mul_i64, ck_neg_i128, ck_neg_i64, ck_rem,
    ck_rem_euclid_i128, ck_rem_i128, ck_rem_i64, ck_shl_usize, ck_shr_usize, ck_sub, ck_sub_i128,
    ck_sub_i64, ck_u32, ck_u8_from_usize, ck_usize_from_i128, ck_usize_from_i64, ck_usize_from_u8,
    exhaust_classical_retraction_census, hamming_weight_bits, q_coupled_form,
    replay_l1_pair_two_moves, run_quad_form_729_census, verify_dephase_and_phase_sum_n2_n3,
    verify_observation_identity_vs_mixing, verify_q_coupled_sq_completion, z2_xor_vec,
    CandidateReadoutAudit, CandidateReadoutKind, CheckedGaussInt, ClassicalZ2Retraction, GaussMat,
    IntQuadForm, Refused, MAX_EXHAUSTIVE_RETRACT_CTXS, MAX_GAUSS_MAT_DIM, MAX_GRID_EVAL_BOUND,
    MAX_QUAD_COEFF_BOUND, MAX_SLICE_STATES, MAX_SLICE_STEPS,
};

#[test]
fn der14600_quadratic_form_729_census_and_two_moves_countermodels() {
    // 1. Exhaustive 729-form census on -4 <= A, D, C <= 4 over -4 <= m, n <= 4.
    let census = run_quad_form_729_census(4, 4).expect("729-form census");
    assert_eq!(census.total_forms, 729);
    assert_eq!(census.slot_disjoint_iff_split_matches, 729);
    assert_eq!(census.outer_keeps_matches, 729);

    // Exact structural counts across the 729 forms:
    // - Split diagonal (`D == 0`): 9 * 1 * 9 = 81 forms.
    // - Isotropic split (`D == 0 && A == C`): 9 forms (`w * (m^2 + n^2)` for -4 <= w <= 4).
    // - PSD + Split + MLaw: 5 forms (`w * (m^2 + n^2)` for 0 <= w <= 4).
    // - Unique PSD + Split + MLaw + CoprimeCount survivor: `(1, 0, 1)` (`E(m, n) = m^2 + n^2`).
    assert_eq!(census.split_diagonal_count, 81);
    assert_eq!(census.isotropic_split_count, 9);
    assert_eq!(census.psd_split_and_mlaw_count, 5);
    assert_eq!(
        census.psd_split_mlaw_and_coprime_survivors,
        vec![(1, 0, 1)]
    );

    // Exact separation of Split (`OWE-10304`) from PSD + MLaw + unit calibration (`A == 1`):
    // In [-4, 4]^3, `A == 1 && C == 1 - D` has 8 forms (`-3 <= D <= 4`), of which 4 are PSD:
    // `(1, 0, 1)` (`E`) and the 3 strictly positive-definite coupled forms `(1, -1, 2)`,
    // `(1, -2, 3)`, and `(1, -3, 4)` (while `(1, 1, 0)` has `f(1, -2) = -1`).
    assert_eq!(census.mlaw_and_unit_atom_count, 8);
    assert_eq!(census.psd_mlaw_and_unit_atom_count, 4);
    assert_eq!(
        census.psd_mlaw_unit_non_split_survivors,
        vec![(1, -3, 4), (1, -2, 3), (1, -1, 2)]
    );
    assert!(census
        .psd_mlaw_coprime_non_split_survivors
        .contains(&(1, -1, 2)));
    assert!(census
        .psd_mlaw_coprime_non_split_survivors
        .contains(&(1, -2, 3)));
    assert!(census
        .psd_mlaw_coprime_non_split_survivors
        .contains(&(3, 2, 1)));

    // Grid `[-4, 4]^2` vs global `Z^2` PSD boundary witnesses: `(0, +-1, 4)` and `(4, +-1, 0)`
    // are nonnegative on `[-4, 4]^2` yet negative at `(+-5, 1)` / `(1, +-5)`.
    assert_eq!(
        census.grid_nonneg_non_psd_forms,
        vec![(0, -1, 4), (0, 1, 4), (4, -1, 0), (4, 1, 0)]
    );
    let q_indef = IntQuadForm { a: 1, d: 1, c: 0 };
    assert!(!q_indef.is_psd().expect("q_indef psd"));
    assert!(q_indef.has_mlaw().expect("q_indef mlaw"));
    assert!(q_indef.has_unit_atom());
    assert_eq!(q_indef.eval(1, -2), Ok(-1));

    let q_1_neg2_3 = IntQuadForm { a: 1, d: -2, c: 3 };
    assert!(q_1_neg2_3.is_strictly_pd().expect("q_1_neg2_3 pd"));
    assert!(q_1_neg2_3.has_mlaw().expect("q_1_neg2_3 mlaw"));
    assert!(q_1_neg2_3.has_coprime_count().expect("q_1_neg2_3 coprime"));
    assert!(!q_1_neg2_3.is_split_diagonal());

    let q_coupled = q_coupled_form().expect("q_coupled");
    assert!(q_coupled.is_strictly_pd().expect("q_coupled pd"));
    assert!(q_coupled.has_mlaw().expect("q_coupled mlaw"));
    assert!(q_coupled.has_coprime_count().expect("q_coupled coprime"));
    assert_eq!(q_coupled.eval(1, 0), Ok(1));
    assert_eq!(q_coupled.eval(0, 1), Ok(2));
    assert_eq!(q_coupled.eval(1, 1), Ok(2));
    assert!(!q_coupled.is_split_diagonal());
    assert_eq!(verify_q_coupled_sq_completion(8), Ok(289));

    // Exact 729-form counts over `[-4, 4]^3`:
    assert_eq!(census.psd_count, 137);
    assert_eq!(census.grid_nonneg_count, 141);
    assert_eq!(census.strictly_pd_count, 120);
    assert_eq!(census.mlaw_count, 61);
    assert_eq!(census.raw_gcd_one_count, 578);
    assert_eq!(census.psd_and_coprime_count, 107);
    assert_eq!(census.pd_and_coprime_count, 99);
    assert_eq!(census.psd_and_mlaw_count, 17);
    assert_eq!(census.pd_and_mlaw_count, 16);
    assert_eq!(census.pd_mlaw_and_coprime_count, 11);
    assert_eq!(census.psd_mlaw_and_coprime_count, 11);
    assert_eq!(
        census.psd_mlaw_coprime_non_split_survivors,
        vec![
            (1, -3, 4),
            (1, -2, 3),
            (1, -1, 2),
            (2, -1, 3),
            (2, 1, 1),
            (3, -1, 4),
            (3, 1, 2),
            (3, 2, 1),
            (4, 1, 3),
            (4, 3, 1),
        ]
    );

    // 2. Bridge to DER-13001 (`ObservationIdentity` Guards A & B vs scale-2 mixing).
    let obs_bridge = verify_observation_identity_vs_mixing().expect("obs bridge");
    assert_eq!(obs_bridge.single_origin_witness_count, 1);
    assert_eq!(obs_bridge.duplicated_witness_count, 1);
    assert_eq!(obs_bridge.duplicated_bound_count, 2);
    assert!(obs_bridge.duplicate_idempotent);
    assert!(obs_bridge.guard_a_distinct_origin_encoding_keeps_mlaw);
    assert!(obs_bridge.guard_b_one_step_nonzero_slots_holds_at_unit);
    assert!(obs_bridge.guard_b_two_step_doubling_obstructs_nonzero);

    // 3. Replay `l1_pair_comparison` (`|a| + |b|`) on -5 <= p, q <= 5 (`q > 0`, 55 pairs)
    //    and on -8 <= p, q <= 8 (`q > 0`, 136 pairs: 0 forward failures, 48 reverse failures).
    let tm = replay_l1_pair_two_moves(2, 5).expect("l1 pair two moves 5");
    assert!(tm.comparison_laws_verified);
    assert_eq!(tm.unit_capacity_lhs, 8);
    assert_eq!(tm.unit_capacity_rhs, 4);
    assert_eq!(tm.unit_capacity_defect, 4);
    assert_eq!(tm.grid_pair_total, 625);
    assert_eq!(tm.grid_capacity_failures, 240);
    assert!(tm.forward_probe_indep_u_v);
    assert_eq!(tm.forward_probe_pairs_checked, 55);
    assert_eq!(tm.forward_probe_failures, 0);
    assert!(!tm.reverse_probe_indep_v_u);
    assert_eq!(tm.reverse_probe_failures, 19);
    assert_eq!(tm.reverse_witness_lhs, 4);
    assert_eq!(tm.reverse_witness_rhs, 1);
    assert_eq!(tm.grid_reciprocity_failures, 128);

    let tm8 = replay_l1_pair_two_moves(2, 8).expect("l1 pair two moves 8");
    assert!(tm8.forward_probe_indep_u_v);
    assert_eq!(tm8.forward_probe_pairs_checked, 136);
    assert_eq!(tm8.forward_probe_failures, 0);
    assert!(!tm8.reverse_probe_indep_v_u);
    assert_eq!(tm8.reverse_probe_failures, 48);
    assert_eq!(tm8.grid_capacity_failures, 240);
    assert_eq!(tm8.grid_reciprocity_failures, 128);
}

#[test]
fn der14601_born_readout_dephasing_phase_sums_and_non_redundancy_table() {
    let mat_audit = verify_dephase_and_phase_sum_n2_n3().expect("dephase audit");
    assert_eq!(mat_audit.n2_phase_sum_terms, 16);
    assert_eq!(mat_audit.n3_phase_sum_terms, 64);
    assert_eq!(mat_audit.n2_pure_states_checked, 25);
    assert_eq!(mat_audit.n3_pure_states_checked, 4);
    assert!(mat_audit.all_dephase_identities_hold);
    assert!(mat_audit.n2_all_ones_cexp_breaks_quad_re);

    let rows = audit_candidate_readouts().expect("candidate readout audit");
    assert_eq!(
        rows,
        vec![
            CandidateReadoutAudit {
                kind: CandidateReadoutKind::Born,
                descends_dephase: true,
                zero_and_nonneg: true,
                split: true,
                mix_law_2_1: true,
                coprime_count: true,
                passes_all_four: true,
            },
            CandidateReadoutAudit {
                kind: CandidateReadoutKind::QuadReAllOnes,
                descends_dephase: false,
                zero_and_nonneg: true,
                split: true,
                mix_law_2_1: true,
                coprime_count: true,
                passes_all_four: false,
            },
            CandidateReadoutAudit {
                kind: CandidateReadoutKind::QCoupled,
                descends_dephase: false,
                zero_and_nonneg: true,
                split: false,
                mix_law_2_1: true,
                coprime_count: true,
                passes_all_four: false,
            },
            CandidateReadoutAudit {
                kind: CandidateReadoutKind::TwoBorn,
                descends_dephase: true,
                zero_and_nonneg: true,
                split: true,
                mix_law_2_1: true,
                coprime_count: false,
                passes_all_four: false,
            },
            CandidateReadoutAudit {
                kind: CandidateReadoutKind::L1Tally,
                descends_dephase: false,
                zero_and_nonneg: true,
                split: true,
                mix_law_2_1: false,
                coprime_count: true,
                passes_all_four: false,
            },
        ]
    );
    let survivors: Vec<CandidateReadoutKind> = rows
        .iter()
        .filter(|r| r.passes_all_four)
        .map(|r| r.kind)
        .collect();
    assert_eq!(survivors, vec![CandidateReadoutKind::Born]);
}

#[test]
fn der14602_quadratic_path_holonomy_step_graphs_and_cyclotomic_sums() {
    let rep = audit_quadratic_path_holonomy().expect("quadratic path holonomy");
    assert_eq!(
        rep.diamond_classes_abs,
        vec![(-2, 4), (-1, 2), (0, 0), (1, 2), (2, 4), (3, 6)]
    );
    assert!(rep.diamond_walk_phase_loop_ratio_verified);
    assert_eq!(
        rep.middle_graph_betti_b1,
        vec![(2, 1), (3, 2), (4, 3), (5, 4)]
    );

    // Check exact `(v, m, b0, rank_d0, b1 = m - v + c)` on all `(n, T)` in `{3, 4, 5} x {2, 3}`.
    let expected_shapes = [
        (3_usize, 2_usize, 9_usize, 18_usize, 8_usize, 10_usize),
        (3, 3, 12, 27, 11, 16),
        (4, 2, 12, 32, 11, 21),
        (4, 3, 16, 48, 15, 33),
        (5, 2, 15, 50, 14, 36),
        (5, 3, 20, 75, 19, 56),
    ];
    assert_eq!(rep.lattice_rows.len(), 12);
    for (idx, &(n, t, v, m, rk, b1)) in expected_shapes.iter().enumerate() {
        let row_z = &rep.lattice_rows[2 * idx];
        let row_nz = &rep.lattice_rows[2 * idx + 1];
        assert_eq!(
            (
                row_z.n_states,
                row_z.steps_t,
                row_z.a,
                row_z.num_places,
                row_z.num_links,
                row_z.comp_count,
                row_z.rank_d0,
                row_z.b1,
                row_z.nonzero_chord_count,
                row_z.is_exact,
            ),
            (n, t, 0, v, m, 1, rk, b1, 0, true)
        );
        assert_eq!(
            (
                row_nz.n_states,
                row_nz.steps_t,
                row_nz.a,
                row_nz.num_places,
                row_nz.num_links,
                row_nz.comp_count,
                row_nz.rank_d0,
                row_nz.b1,
                row_nz.is_exact,
            ),
            (n, t, 1, v, m, 1, rk, b1, false)
        );
        assert!(row_nz.nonzero_chord_count > 0);
    }

    assert!(rep.n2_all_factorized);
    assert!(rep.n3_all_factorized_norm3);
    assert_eq!(rep.n4_a1_even_zero_count, 8);
    assert_eq!(rep.n4_a1_odd_four_i_count, 8);
    assert!(rep.n4_a2_all_factorized_norm16);
    assert!(rep.n4_a0_all_exact_four);
    assert!(rep.n5_all_factorized_norm5);
}

#[test]
fn der14603_classical_zero_class_retraction_exhaustive_censuses() {
    // 1. Mermin-Peres (`9` vars, `6` ctxs, `2^6 = 64` targets: `32` classical vs `32` contextual).
    let (mp_sys, mp_target, mp_even) = z2_fixture_mermin_peres().expect("mp fixture");
    let mp_cen = exhaust_classical_retraction_census("mermin_peres", &mp_sys).expect("mp census");
    assert_eq!(
        (
            mp_cen.num_vars,
            mp_cen.num_ctxs,
            mp_cen.rank_d0,
            mp_cen.dim_h1,
            mp_cen.total_targets,
            mp_cen.classical_fixed_count,
            mp_cen.contextual_count,
            mp_cen.min_contextual_defect_weight,
            mp_cen.max_contextual_defect_weight,
        ),
        (9, 6, 5, 1, 64, 32, 32, Some(1), 1)
    );
    assert!(mp_cen.idempotent_on_all);
    assert!(mp_cen.fixed_iff_class_zero_on_all);
    assert!(mp_cen.defect_preserves_class_on_all);
    assert!(mp_cen.xor_linear_on_all_pairs);
    assert!(mp_cen.all_contextual_achieve_min_classical_distance);

    let mp_ret = ClassicalZ2Retraction::from_system_checked(&mp_sys).expect("mp ret");
    assert_eq!(mp_ret.retract_target(&mp_even), Ok(mp_even.clone()));
    assert_eq!(mp_ret.contextual_defect(&mp_even), Ok(vec![0, 0, 0, 0, 0, 0]));
    assert_eq!(mp_ret.retract_target(&mp_target), Ok(vec![0, 0, 0, 0, 0, 0]));
    assert_eq!(
        mp_ret.contextual_defect(&mp_target),
        Ok(vec![0, 0, 0, 0, 0, 1])
    );

    // 2. GHZ (`6` vars, `4` ctxs, `2^4 = 16` targets: `8` classical vs `8` contextual).
    let (ghz_sys, ghz_target, ghz_flipped) = z2_fixture_ghz().expect("ghz fixture");
    let ghz_cen = exhaust_classical_retraction_census("ghz", &ghz_sys).expect("ghz census");
    assert_eq!(
        (
            ghz_cen.num_vars,
            ghz_cen.num_ctxs,
            ghz_cen.rank_d0,
            ghz_cen.dim_h1,
            ghz_cen.total_targets,
            ghz_cen.classical_fixed_count,
            ghz_cen.contextual_count,
            ghz_cen.min_contextual_defect_weight,
            ghz_cen.max_contextual_defect_weight,
        ),
        (6, 4, 3, 1, 16, 8, 8, Some(1), 1)
    );
    assert!(ghz_cen.idempotent_on_all);
    assert!(ghz_cen.fixed_iff_class_zero_on_all);
    assert!(ghz_cen.defect_preserves_class_on_all);
    assert!(ghz_cen.xor_linear_on_all_pairs);
    assert!(ghz_cen.all_contextual_achieve_min_classical_distance);

    let ghz_ret = ClassicalZ2Retraction::from_system_checked(&ghz_sys).expect("ghz ret");
    assert_eq!(ghz_ret.retract_target(&ghz_flipped), Ok(ghz_flipped.clone()));
    assert_eq!(
        ghz_ret.contextual_defect(&ghz_flipped),
        Ok(vec![0, 0, 0, 0])
    );
    assert_eq!(ghz_ret.retract_target(&ghz_target), Ok(vec![0, 1, 1, 0]));
    assert_eq!(ghz_ret.contextual_defect(&ghz_target), Ok(vec![0, 0, 0, 1]));

    // 3. 3-window Specker (`3` vars, `3` ctxs, `2^3 = 8` targets: `4` classical vs `4` contextual).
    let (sp_sys, sp_target, sp_all_odd) = z2_fixture_specker_triangle().expect("specker fixture");
    let sp_cen = exhaust_classical_retraction_census("specker", &sp_sys).expect("specker census");
    assert_eq!(
        (
            sp_cen.num_vars,
            sp_cen.num_ctxs,
            sp_cen.rank_d0,
            sp_cen.dim_h1,
            sp_cen.total_targets,
            sp_cen.classical_fixed_count,
            sp_cen.contextual_count,
            sp_cen.min_contextual_defect_weight,
            sp_cen.max_contextual_defect_weight,
        ),
        (3, 3, 2, 1, 8, 4, 4, Some(1), 1)
    );
    assert!(sp_cen.idempotent_on_all);
    assert!(sp_cen.fixed_iff_class_zero_on_all);
    assert!(sp_cen.defect_preserves_class_on_all);
    assert!(sp_cen.xor_linear_on_all_pairs);
    assert!(sp_cen.all_contextual_achieve_min_classical_distance);

    let sp_ret = ClassicalZ2Retraction::from_system_checked(&sp_sys).expect("specker ret");
    assert_eq!(sp_ret.contextual_defect(&sp_target), Ok(vec![0, 0, 1]));
    assert_eq!(sp_ret.contextual_defect(&sp_all_odd), Ok(vec![0, 0, 1]));

    // 4. Positive controls: 4-cycle even cover (`8` classical vs `8` contextual) and
    //    3-path open cover (`dim H^1 = 0`: all `8` targets fixed classical, `0` contextual).
    let (cyc_sys, _, _) = z2_fixture_four_context_even_control().expect("cycle4 fixture");
    let cyc_cen = exhaust_classical_retraction_census("cycle4", &cyc_sys).expect("cycle4 census");
    assert_eq!(
        (cyc_cen.classical_fixed_count, cyc_cen.contextual_count),
        (8, 8)
    );
    let (path_sys, _) = z2_fixture_three_context_path_control().expect("path3 fixture");
    let path_cen = exhaust_classical_retraction_census("path3", &path_sys).expect("path3 census");
    assert_eq!(
        (
            path_cen.dim_h1,
            path_cen.classical_fixed_count,
            path_cen.contextual_count,
            path_cen.min_contextual_defect_weight,
        ),
        (0, 8, 0, None)
    );
}

#[test]
fn stage6_checked_arithmetic_and_model_refusal_paths() {
    // Overflow refusals across all checked integer widths and shifts.
    assert_eq!(ck_add(usize::MAX, 1, "u_add"), Err(Refused::Overflow { op: "u_add" }));
    assert_eq!(ck_sub(0, 1, "u_sub"), Err(Refused::Overflow { op: "u_sub" }));
    assert_eq!(ck_mul(usize::MAX, 2, "u_mul"), Err(Refused::Overflow { op: "u_mul" }));
    assert_eq!(ck_div(1, 0, "u_div"), Err(Refused::Overflow { op: "u_div" }));
    assert_eq!(ck_rem(1, 0, "u_rem"), Err(Refused::Overflow { op: "u_rem" }));
    assert_eq!(ck_shl_usize(1, 128, "u_shl"), Err(Refused::Overflow { op: "u_shl" }));
    assert_eq!(
        ck_shl_usize(1usize << (usize::BITS - 1), 1, "u_shl_hi"),
        Err(Refused::Overflow { op: "u_shl_hi" })
    );
    assert_eq!(
        ck_shl_usize(usize::MAX, 1, "u_shl_max"),
        Err(Refused::Overflow { op: "u_shl_max" })
    );
    assert_eq!(ck_shl_usize(0, 7, "u_shl_zero"), Ok(0));
    assert_eq!(ck_shr_usize(1, 128, "u_shr"), Err(Refused::Overflow { op: "u_shr" }));
    assert_eq!(ck_u8_from_usize(256, "u8_conv"), Err(Refused::Overflow { op: "u8_conv" }));
    assert_eq!(ck_usize_from_u8(7, "u8_to_u"), Ok(7));
    assert_eq!(ck_u32(5, "u32_ok"), Ok(5));
    assert_eq!(ck_usize_from_i64(-1, "neg_to_u"), Err(Refused::Overflow { op: "neg_to_u" }));
    assert_eq!(ck_i64_from_i128(i128::MAX, "i128_to_i64"), Err(Refused::Overflow { op: "i128_to_i64" }));
    assert_eq!(ck_usize_from_i128(-1, "neg128_to_u"), Err(Refused::Overflow { op: "neg128_to_u" }));
    assert_eq!(ck_i64_from_usize(usize::MAX, "u_to_i64"), Err(Refused::Overflow { op: "u_to_i64" }));
    assert_eq!(ck_i128_from_usize(9, "u_to_i128"), Ok(9));
    assert_eq!(ck_i128_from_i64(-9, "i64_to_i128"), Ok(-9));

    assert_eq!(ck_add_i64(i64::MAX, 1, "i64_add"), Err(Refused::Overflow { op: "i64_add" }));
    assert_eq!(ck_sub_i64(i64::MIN, 1, "i64_sub"), Err(Refused::Overflow { op: "i64_sub" }));
    assert_eq!(ck_mul_i64(i64::MAX, 2, "i64_mul"), Err(Refused::Overflow { op: "i64_mul" }));
    assert_eq!(ck_div_i64(1, 0, "i64_div"), Err(Refused::Overflow { op: "i64_div" }));
    assert_eq!(ck_rem_i64(1, 0, "i64_rem"), Err(Refused::Overflow { op: "i64_rem" }));
    assert_eq!(ck_neg_i64(i64::MIN, "i64_neg"), Err(Refused::Overflow { op: "i64_neg" }));
    assert_eq!(ck_abs_i64(i64::MIN, "i64_abs"), Err(Refused::Overflow { op: "i64_abs" }));
    assert_eq!(ck_gcd_i64(-12, 18, "gcd_ok"), Ok(6));

    assert_eq!(ck_add_i128(i128::MAX, 1, "i128_add"), Err(Refused::Overflow { op: "i128_add" }));
    assert_eq!(ck_sub_i128(i128::MIN, 1, "i128_sub"), Err(Refused::Overflow { op: "i128_sub" }));
    assert_eq!(ck_mul_i128(i128::MAX, 2, "i128_mul"), Err(Refused::Overflow { op: "i128_mul" }));
    assert_eq!(ck_div_i128(1, 0, "i128_div"), Err(Refused::Overflow { op: "i128_div" }));
    assert_eq!(ck_rem_i128(1, 0, "i128_rem"), Err(Refused::Overflow { op: "i128_rem" }));
    assert_eq!(ck_rem_euclid_i128(5, 0, "euclid_0"), Err(Refused::Overflow { op: "euclid_0" }));
    assert_eq!(ck_neg_i128(i128::MIN, "i128_neg"), Err(Refused::Overflow { op: "i128_neg" }));
    assert_eq!(ck_abs_i128(i128::MIN, "i128_abs"), Err(Refused::Overflow { op: "i128_abs" }));

    // Domain-bound and invalid-model refusals across Stage 6 builders.
    assert!(matches!(
        checked_sym_range_i64(-1, "b", 4),
        Err(Refused::InvalidModel { .. })
    ));
    assert_eq!(
        run_quad_form_729_census(MAX_QUAD_COEFF_BOUND + 1, 2),
        Err(Refused::DomainBound {
            param: "coeff_bound",
            given: (MAX_QUAD_COEFF_BOUND + 1) as usize,
            max: MAX_QUAD_COEFF_BOUND as usize,
        })
    );
    assert_eq!(
        run_quad_form_729_census(2, MAX_GRID_EVAL_BOUND + 1),
        Err(Refused::DomainBound {
            param: "eval_bound",
            given: (MAX_GRID_EVAL_BOUND + 1) as usize,
            max: MAX_GRID_EVAL_BOUND as usize,
        })
    );
    assert!(matches!(
        replay_l1_pair_two_moves(2, 0),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        check_l1_probe_indep_grid((1, 0), (0, 1), 0),
        Err(Refused::InvalidModel { .. })
    ));
    assert_eq!(
        GaussMat::pure_density(&[]),
        Err(Refused::DomainBound {
            param: "pure_density_dim",
            given: 0,
            max: MAX_GAUSS_MAT_DIM,
        })
    );
    assert!(matches!(
        GaussMat::new_checked(2, vec![vec![CheckedGaussInt::ONE]]),
        Err(Refused::InvalidModel { .. })
    ));
    let m2 = GaussMat::pure_density(&[CheckedGaussInt::ONE, CheckedGaussInt::ZERO]).expect("m2");
    assert_eq!(m2.dim(), 2);
    assert_eq!(m2.entries().len(), 2);
    assert_eq!(m2.validate_checked(), Ok(()));
    assert!(matches!(
        m2.quad_re(&[CheckedGaussInt::ONE]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        m2.dconj(&[CheckedGaussInt::ONE]),
        Err(Refused::InvalidModel { .. })
    ));

    assert_eq!(
        build_quad_middle_graph(0, 1, 0, 0),
        Err(Refused::DomainBound {
            param: "m_states",
            given: 0,
            max: MAX_SLICE_STATES,
        })
    );
    assert_eq!(
        build_time_sliced_lattice_graph(1, 2, 1),
        Err(Refused::DomainBound {
            param: "n_states",
            given: 1,
            max: MAX_SLICE_STATES,
        })
    );
    assert_eq!(
        build_time_sliced_lattice_graph(3, MAX_SLICE_STEPS + 1, 1),
        Err(Refused::DomainBound {
            param: "steps_t",
            given: MAX_SLICE_STEPS + 1,
            max: MAX_SLICE_STEPS,
        })
    );

    // NonExactCochain refusal from Stage 5 bridge on `quadDiamondGraph(1)`.
    let dg1 = build_quad_diamond_graph(1).expect("dg1");
    let dan1 = analyze_graph_cohomology(&dg1).expect("dan1");
    let w1 = dg1.default_cochain1().expect("w1");
    assert!(matches!(
        Refused::from(solve_exact_potential(&dg1, &dan1, &w1).unwrap_err()),
        Refused::NonExactCochain { .. }
    ));

    // ClassicalZ2Retraction validation refusals.
    assert!(matches!(
        z2_xor_vec(&[0, 1], &[0]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        z2_xor_vec(&[0, 2], &[0, 1]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        hamming_weight_bits(&[0, 3]),
        Err(Refused::InvalidModel { .. })
    ));
    let cap_ctxs: Vec<Vec<usize>> = (0..MAX_EXHAUSTIVE_RETRACT_CTXS)
        .map(|i| vec![i % 4, (i + 1) % 4])
        .collect();
    let cap_sys = Z2CechSystem::from_contexts_checked(4, cap_ctxs).expect("cap sys");
    let cap_ret = ClassicalZ2Retraction::from_system_checked(&cap_sys).expect("cap ret");
    assert_eq!(cap_ret.sys().num_ctxs, MAX_EXHAUSTIVE_RETRACT_CTXS);
    assert_eq!(cap_ret.analysis().num_ctxs, MAX_EXHAUSTIVE_RETRACT_CTXS);
    assert_eq!(cap_ret.validate_checked(), Ok(()));
    let cap_cen = exhaust_classical_retraction_census("cap7", &cap_sys).expect("cap7 census");
    assert_eq!(cap_cen.total_targets, 1usize << MAX_EXHAUSTIVE_RETRACT_CTXS);
    assert!(cap_cen.xor_linear_on_all_pairs);

    let big_ctxs: Vec<Vec<usize>> = (0..=MAX_EXHAUSTIVE_RETRACT_CTXS)
        .map(|i| vec![i % 4])
        .collect();
    let big_sys = Z2CechSystem::from_contexts_checked(4, big_ctxs).expect("big sys");
    assert_eq!(
        exhaust_classical_retraction_census("too_big", &big_sys),
        Err(Refused::DomainBound {
            param: "retract_num_ctxs",
            given: MAX_EXHAUSTIVE_RETRACT_CTXS + 1,
            max: MAX_EXHAUSTIVE_RETRACT_CTXS,
        })
    );
}
