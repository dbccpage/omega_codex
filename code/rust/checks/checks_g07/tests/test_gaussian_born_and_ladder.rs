//! Integration checks for `DER-12310..12312` (`GaussianQuadraticSelector`),
//! `DER-12410` (`BornPresentationBridge`), and `DER-11101` (`TallyLadderFourRun`).

use num_traits::Zero;
use omega_codex_kernels::spine::information::born_presentation_bridge::{
    born_weight, count_noncontextual_mermin_peres_assignments, h2_step, mat4_adj, mat4_id,
    mat4_mul, mat4_neg_id, mermin_peres_grid,
};
use omega_codex_kernels::spine::information::gaussian_quadratic_selector::{
    c4_mix, eval_q, finite_test_adversary_params, gi_neg, gi_turn, h2_mix, in_h2_image, is_psd,
    is_quarter_turn_invariant, keeps_sylvester_weight, orbit_decomp, quad_non_sep, rat_frac,
    rat_i128, seed_readout, sym_non_sep, Gi,
};
use omega_codex_kernels::spine::information::tally_ladder_four_run::{
    check_no_rational_sq_half, check_retention_trajectory, four_run_gluing_residual, ladder_cap,
    rat_frac as tl_frac, rat_i64 as tl_i64,
};

#[test]
fn sylvester_psd_forms_keep_weight_at_n2_n4_n8_without_quarter_turn() {
    // Rank-1 form q(m,n) = m^2 and anisotropic PSD form q(m,n) = 2 m^2 + 2 m n + n^2
    let forms = [
        (rat_i128(1), rat_i128(0), rat_i128(0), false),
        (rat_i128(2), rat_i128(1), rat_i128(1), false),
        (rat_i128(3), rat_i128(0), rat_i128(3), true),
    ];
    for (a, b, c, want_iso) in forms {
        assert!(is_psd(&a, &b, &c));
        assert_eq!(is_quarter_turn_invariant(&a, &b, &c), want_iso);
        let q = |z: Gi| eval_q(&a, &b, &c, z);
        // k = 1 (N = 2, c = 2), k = 2 (N = 4, c = 4), k = 3 (N = 8, c = 8)
        assert!(keeps_sylvester_weight(1, q, &rat_i128(2), &[(2, -1), (-3, 4)]));
        assert!(keeps_sylvester_weight(
            2,
            q,
            &rat_i128(4),
            &[(1, 2), (-1, 3), (0, -2), (4, 1)]
        ));
        assert!(keeps_sylvester_weight(
            3,
            q,
            &rat_i128(8),
            &[(1, 0), (0, 1), (2, -1), (-1, 2), (3, 1), (-2, -2), (0, 3), (1, -3)]
        ));
        // Negative control: wrong multiplier c = 2 fails at N = 4 on nonzero input
        assert!(!keeps_sylvester_weight(
            2,
            q,
            &rat_i128(2),
            &[(1, 0), (0, 1), (0, 0), (0, 0)]
        ));
    }
}

#[test]
fn finite_test_list_never_forces_quarter_turn_invariance() {
    let finite_tests: Vec<(Gi, Gi)> = vec![
        ((1, 0), (0, 1)),
        ((2, 3), (-1, 4)),
        ((-5, 2), (3, -7)),
    ];
    let (a, b, c) = finite_test_adversary_params(&finite_tests);
    assert!(is_psd(&a, &b, &c));
    assert!(!is_quarter_turn_invariant(&a, &b, &c));
    let q = |z: Gi| eval_q(&a, &b, &c, z);
    for &(u, v) in &finite_tests {
        assert!(keeps_sylvester_weight(1, q, &rat_i128(2), &[u, v]));
    }
    // Violates quarter-turn invariance at (1, 1): q(i*(1,1)) = q(-1,1) = A - 2B + C != A + 2B + C
    assert_ne!(q(gi_turn((1, 1))), q((1, 1)));
}

#[test]
fn cyclic_c4_forces_c4_and_rejects_anisotropic_psd_forms() {
    let sample = [(1, 2), (-2, 1), (3, 0), (0, -1)];
    let mixed = c4_mix(sample);
    let iso = |z: Gi| eval_q(&rat_i128(5), &rat_i128(0), &rat_i128(5), z);
    let lhs_iso: num_rational::BigRational = mixed.iter().copied().map(iso).sum();
    let rhs_iso: num_rational::BigRational = sample.iter().copied().map(iso).sum();
    assert_eq!(lhs_iso, rat_i128(4) * rhs_iso);

    // Anisotropic form q(m, n) = m^2 keeps H_4 weight yet FAILS C_4 weight-keeping on [(0,0),(1,0),(0,0),(0,0)]!
    let rank1 = |z: Gi| eval_q(&rat_i128(1), &rat_i128(0), &rat_i128(0), z);
    let spike1 = [(0, 0), (1, 0), (0, 0), (0, 0)];
    let mixed_sp = c4_mix(spike1);
    let lhs_aniso: num_rational::BigRational = mixed_sp.iter().copied().map(rank1).sum();
    let rhs_aniso: num_rational::BigRational = spike1.iter().copied().map(rank1).sum();
    assert_ne!(lhs_aniso, rat_i128(4) * rhs_aniso);
}

#[test]
fn non_separable_h2_orbit_peeling_and_witnesses() {
    for c_val in [rat_i128(0), rat_i128(1), rat_i128(2), rat_frac(7, 3)] {
        let f = |s: (Gi, Gi)| {
            if s == ((1, 0), (0, 0)) {
                rat_i128(1)
            } else {
                rat_i128(0)
            }
        };
        for a1 in -2..=2 {
            for b1 in -2..=2 {
                let p = ((a1, 0), (b1, 1));
                if p != ((0, 0), (0, 0)) {
                    let (k, seed) = orbit_decomp(p);
                    assert!(!in_h2_image(seed));
                    let mut cur = seed;
                    for _ in 0..k {
                        cur = h2_mix(cur);
                    }
                    assert_eq!(cur, p);
                }
                let lhs = seed_readout(&c_val, f, h2_mix(p));
                let rhs = &c_val * seed_readout(&c_val, f, p);
                assert_eq!(lhs, rhs);
            }
        }
    }
    // Non-separable witnesses at c = 2
    assert_eq!(
        quad_non_sep(h2_mix(((2, 1), (-1, 3)))),
        rat_i128(2) * quad_non_sep(((2, 1), (-1, 3)))
    );
    assert_ne!(
        quad_non_sep(((1, 0), (1, 0))),
        quad_non_sep(((1, 0), (0, 0))) + quad_non_sep(((0, 0), (1, 0)))
    );

    let p = ((2, 0), (3, 0));
    assert_eq!(sym_non_sep((p.1, p.0)), sym_non_sep(p));
    assert_eq!(sym_non_sep((gi_neg(p.0), p.1)), sym_non_sep(p));
    assert_eq!(sym_non_sep(h2_mix(p)), rat_i128(2) * sym_non_sep(p));
    assert_ne!(
        sym_non_sep(((1, 0), (0, 1))),
        sym_non_sep(((1, 0), (0, 0))) + sym_non_sep(((0, 0), (0, 1)))
    );
}

#[test]
fn born_presentation_phase_erasure_and_mermin_peres_square() {
    // Parseval identity and phase-erased single-step ambiguity
    let (p_plus, m_plus) = h2_step((1, 0), (1, 0));
    let (p_minus, m_minus) = h2_step((1, 0), (-1, 0));
    assert_eq!(born_weight((1, 0)), born_weight((-1, 0)));
    assert_eq!((born_weight(p_plus), born_weight(m_plus)), (4, 0));
    assert_eq!((born_weight(p_minus), born_weight(m_minus)), (0, 4));

    // Mermin-Peres 3x3 square on Z[i]^4
    let grid = mermin_peres_grid();
    let id4 = mat4_id();
    let neg_id4 = mat4_neg_id();
    for r in 0..3 {
        for c in 0..3 {
            assert_eq!(mat4_adj(&grid[r][c]), grid[r][c]);
            assert_eq!(mat4_mul(&grid[r][c], &grid[r][c]), id4);
        }
        // Row commutativity & product +I
        for c1 in 0..3 {
            for c2 in 0..3 {
                assert_eq!(
                    mat4_mul(&grid[r][c1], &grid[r][c2]),
                    mat4_mul(&grid[r][c2], &grid[r][c1])
                );
            }
        }
        let rprod = mat4_mul(&mat4_mul(&grid[r][0], &grid[r][1]), &grid[r][2]);
        assert_eq!(rprod, id4);
    }
    for c in 0..3 {
        for r1 in 0..3 {
            for r2 in 0..3 {
                assert_eq!(
                    mat4_mul(&grid[r1][c], &grid[r2][c]),
                    mat4_mul(&grid[r2][c], &grid[r1][c])
                );
            }
        }
        let cprod = mat4_mul(&mat4_mul(&grid[0][c], &grid[1][c]), &grid[2][c]);
        if c < 2 {
            assert_eq!(cprod, id4);
        } else {
            assert_eq!(cprod, neg_id4);
        }
    }
    assert_eq!(count_noncontextual_mermin_peres_assignments(), 0);
}

#[test]
fn tally_ladder_four_run_gluing_incommensurability_and_retention() {
    assert_eq!(ladder_cap(1), tl_i64(2));
    assert_eq!(ladder_cap(2), tl_i64(1));
    assert_eq!(ladder_cap(3), tl_frac(4, 5));
    assert_eq!(ladder_cap(4), tl_frac(2, 3));

    // Exhaustive 625-point check on {-2..=2}^4
    let mut count = 0usize;
    let mut nonzero_joint = 0usize;
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                for d in -2..=2 {
                    count += 1;
                    let (sos, joint) = four_run_gluing_residual(a, b, c, d);
                    assert!(sos >= num_rational::BigRational::zero());
                    if !joint.is_zero() {
                        nonzero_joint += 1;
                    }
                }
            }
        }
    }
    assert_eq!(count, 625);
    assert!(nonzero_joint > 0);

    // No rational cap c = p/q satisfies c^2 == 1/2
    assert!(check_no_rational_sq_half(200));

    // Retention channel trajectory keeps L1 total and decays geometrically
    assert!(check_retention_trajectory(
        &tl_frac(3, 5),
        &tl_i64(-10),
        &tl_i64(0),
        8
    ));
}

#[test]
fn boundary_extremes_avoid_wrapping_across_gaussian_born_and_ladder() {
    use omega_codex_kernels::spine::information::born_presentation_bridge::gi_conj as born_conj;
    use omega_codex_kernels::spine::information::gaussian_quadratic_selector::h2_parent;
    use omega_codex_kernels::spine::information::tally_ladder_four_run::four_run_step_energy;

    // Non-positive bound on check_no_rational_sq_half is vacuously true without wrapping -i64::MIN.
    assert!(check_no_rational_sq_half(0));
    assert!(check_no_rational_sq_half(i64::MIN));

    // BigInt intermediates handle i64::MIN / i64::MAX differences in four_run_step_energy & gluing.
    let e_ext = four_run_step_energy([i64::MIN, i64::MAX, i64::MIN, i64::MAX]);
    assert!(e_ext > tl_i64(0));
    let (sos_ext, _) = four_run_gluing_residual(i64::MIN, i64::MAX, i64::MIN, i64::MAX);
    assert!(sos_ext > tl_i64(0));

    // i128::MAX parity and midpoint peeling in GaussianQuadraticSelector do not wrap.
    assert!(in_h2_image(((i128::MAX, 0), (i128::MAX, 0))));
    assert_eq!(
        h2_parent(((i128::MAX, 0), (i128::MAX, 0))),
        ((i128::MAX, 0), (0, 0))
    );
    let (a_adv, b_adv, c_adv) =
        finite_test_adversary_params(&[((i128::MAX / 2, 0), (i128::MAX / 2, 0))]);
    assert!(is_psd(&a_adv, &b_adv, &c_adv));
    assert!(quad_non_sep(((i128::MAX, 0), (i128::MAX, 0))) > rat_i128(0));
    assert!(sym_non_sep(((i128::MAX, 0), (i128::MAX, 0))) > rat_i128(0));

    // Checked i64 / i128 panic on unrepresentable outputs rather than wrapping in --release.
    assert!(std::panic::catch_unwind(|| born_conj((0, i64::MIN))).is_err());
    assert!(std::panic::catch_unwind(|| born_weight((i64::MIN, 0))).is_err());
    assert!(std::panic::catch_unwind(|| gi_turn((0, i128::MIN))).is_err());
}
