//! Integration checks for Milestone 5 extensions `DER-11510..11514`:
//! `RootOrderAllModuli`, `PlaceQuadraticCalculus`, `DestinationCost`,
//! `QiMatrixCayley`, and `ClassicalBranchResidual`.

use num_traits::Zero;
use omega_codex_kernels::spine::information::phase_kernels::classical_branch_residual::{
    discrete_laplacian, gauss_series, local_dirichlet, qi_real, rat_frac, rat_i64,
    stationary_schrod_residual, TruncSeriesQi,
};
use omega_codex_kernels::spine::information::phase_kernels::destination_cost::exhaustive_dest_equivalence;
use omega_codex_kernels::spine::information::phase_kernels::place_quadratic_calculus::{
    check_place_quad_instance, predicted_place_quad,
};
use omega_codex_kernels::spine::information::phase_kernels::qi_matrix_cayley::{
    euler_step, qi_from_i64, qi_is_zero, vec_norm_sq, QiMat,
};
use omega_codex_kernels::spine::information::phase_kernels::root_order_all_moduli::{
    anchored_costs, n2_self_compose_diag_vanishes, n4_even_rival_cost, predicted_n2,
    shift_cost_keeps_mass, strip_prime,
};
use omega_codex_kernels::spine::information::phase_kernels::site_cost::functions;

#[test]
fn root_order_all_moduli_n2_odd_primes_and_n4_even_rival() {
    // 1. Exhaustive N = 2 check across all moduli M = 1..=24
    for m_mod in 1..=24 {
        for c1 in 0..m_mod {
            let actual = shift_cost_keeps_mass(2, m_mod, &[0, c1]);
            let pred = predicted_n2(m_mod, c1);
            assert_eq!(actual, pred, "N=2 mismatch at M={m_mod}, c1={c1}");
            if actual {
                assert!(n2_self_compose_diag_vanishes(m_mod, c1));
            }
        }
    }

    // 2. Odd prime p = 3 across ALL moduli M = 1..=15: keepers exist iff 3 | M, and every keeper
    //    is a multiple of s = M / 3!
    for m_mod in 1..=15 {
        let (a, m_rem) = strip_prime(3, m_mod);
        assert_eq!(3usize.pow(a) * m_rem, m_mod);
        assert_ne!(m_rem % 3, 0);

        let mut keepers = Vec::new();
        for c in anchored_costs(3, m_mod) {
            if shift_cost_keeps_mass(3, m_mod, &c) {
                keepers.push(c);
            }
        }
        if m_mod % 3 != 0 {
            assert!(keepers.is_empty(), "expected zero keepers at p=3, M={m_mod}");
        } else {
            let sub_step = m_mod / 3;
            // Exactly 6 keepers at each multiple of 3: 2 choices of nonzero quadratic coeff * 3 linear shifts!
            assert_eq!(keepers.len(), 6, "expected 6 keepers at p=3, M={m_mod}");
            for c in &keepers {
                assert!(c.iter().all(|&v| v % sub_step == 0), "non-subgroup keeper {c:?} at M={m_mod}");
            }
        }
    }

    // 3. Even-modulus N = 4 rival c = [0, 0, 0, q] at M = 2*q (including odd q = 3, 5, 7 where 4 does NOT divide M!)
    for q in [1usize, 2, 3, 5, 7] {
        let rival = n4_even_rival_cost(q);
        assert!(shift_cost_keeps_mass(4, 2 * q, &rival));
    }
}

#[test]
fn place_quadratic_calculus_exhaustive_p3_and_nonuniform_beta() {
    let p = 3;
    let fs = functions(p);
    let gamma = [2i64, 0, 1];
    let eps = [1i64, 2, 0];
    let zeta = [0i64, 1, 2];
    let v = [1i64, 0, 2];

    let mut keepers = 0usize;
    for alpha in &fs {
        for beta in &fs {
            for delta in &fs {
                assert!(check_place_quad_instance(
                    p, alpha, beta, &gamma, delta, &eps, &zeta, &v
                ));
                if predicted_place_quad(p, alpha, beta, delta) {
                    keepers += 1;
                }
            }
        }
    }
    // 3 uniform alphas * 6 bijections pi(y) * 3^3 choices of beta (since for each alpha and bijection pi,
    // delta(y) = pi(y) - beta(y)*y mod 3 is uniquely determined for EVERY beta in fs!) = 3 * 6 * 27 = 486!
    assert_eq!(keepers, 3 * 6 * 27);

    // Witness: non-uniform beta = [0, 1, 1] with alpha = [1, 1, 1], delta = [0, 0, 0] keeps mass at p = 3!
    assert!(predicted_place_quad(3, &[1, 1, 1], &[0, 1, 1], &[0, 0, 0]));
    assert!(check_place_quad_instance(
        3,
        &[1, 1, 1],
        &[0, 1, 1],
        &[0, 0, 0],
        &[0, 0, 0],
        &[0, 0, 0],
        &[0, 0, 0],
        &[0, 0, 0],
    ));
}

#[test]
fn destination_cost_exhaustive_p3_p5_p7() {
    assert_eq!(exhaustive_dest_equivalence(3), (27, 2));
    assert_eq!(exhaustive_dest_equivalence(5), (3125, 4));
    assert_eq!(exhaustive_dest_equivalence(7), (823_543, 6));
}

#[test]
fn qi_matrix_cayley_unitarity_and_euler_norm_growth() {
    // 2x2 Hermitian H = [[1, 1+i], [1-i, -2]] over Q(i)
    let h2 = QiMat {
        n: 2,
        rows: vec![
            vec![qi_from_i64(1, 0), qi_from_i64(1, 1)],
            vec![qi_from_i64(1, -1), qi_from_i64(-2, 0)],
        ],
    };
    assert!(h2.is_hermitian());

    // 3x3 Hermitian H over Q(i)
    let h3 = QiMat {
        n: 3,
        rows: vec![
            vec![qi_from_i64(2, 0), qi_from_i64(0, 1), qi_from_i64(1, -1)],
            vec![qi_from_i64(0, -1), qi_from_i64(-1, 0), qi_from_i64(2, 1)],
            vec![qi_from_i64(1, 1), qi_from_i64(2, -1), qi_from_i64(0, 0)],
        ],
    };
    assert!(h3.is_hermitian());

    for (h, psi) in [
        (&h2, vec![qi_from_i64(1, 0), qi_from_i64(0, 1)]),
        (
            &h3,
            vec![qi_from_i64(1, 1), qi_from_i64(-1, 0), qi_from_i64(0, 2)],
        ),
    ] {
        let half_dt = rat_frac(1, 3);
        let u = h.cayley_step(&half_dt).expect("I + i s H must be invertible");
        let id = QiMat::identity(h.n);
        assert_eq!(u.adjoint().mul(&u), id);
        assert_eq!(u.mul(&u.adjoint()), id);

        let u_psi = u.apply(&psi);
        assert_eq!(vec_norm_sq(&u_psi), vec_norm_sq(&psi));

        // First-order Euler step strictly inflates norm by dt^2 ||H psi||^2
        let dt = rat_frac(2, 3);
        let e_psi = euler_step(h, &dt, &psi);
        let h_psi = h.apply(&psi);
        assert_eq!(
            vec_norm_sq(&e_psi),
            vec_norm_sq(&psi) + &dt * &dt * vec_norm_sq(&h_psi)
        );
        assert!(vec_norm_sq(&e_psi) > vec_norm_sq(&psi));
    }
}

#[test]
fn classical_branch_residual_plane_wave_gaussian_and_dirichlet_step() {
    let m = rat_i64(2);
    let hbar = rat_i64(3);
    let sigma = rat_i64(5);
    let len = 10;
    let v_zero = TruncSeriesQi::zero(len);

    // 1. Constant amplitude envelope (plane wave at rest): residual identically zero
    let a_const = TruncSeriesQi::constant(len, qi_real(rat_i64(7)));
    let res_const = stationary_schrod_residual(&m, &hbar, &v_zero, &a_const);
    assert!(res_const.coeffs.iter().all(qi_is_zero));

    // 2. Stationary Gaussian envelope: H = 0, C = 0, yet Schrodinger residual at x = 0 equals
    //    -hbar^2 / (4 m sigma^2) != 0!
    let a_gauss = gauss_series(&sigma, len);
    assert_eq!(a_gauss.coeffs[0], qi_real(rat_i64(1)));
    let res_gauss = stationary_schrod_residual(&m, &hbar, &v_zero, &a_gauss);
    let expected_origin = -(&hbar * &hbar) / (rat_i64(4) * &m * &sigma * &sigma);
    assert_eq!(res_gauss.coeffs[0], qi_real(expected_origin.clone()));
    assert!(!expected_origin.is_zero());

    // 3. Exact harmonic potential V(x) = (hbar^2 / (8 m sigma^4)) x^2 - hbar^2 / (4 m sigma^2)
    //    cancels the Gaussian curvature term to zero across all truncated degrees!
    let mut v_harm = TruncSeriesQi::zero(len);
    v_harm.coeffs[0] = qi_real(expected_origin);
    v_harm.coeffs[2] = qi_real(
        (&hbar * &hbar)
            / (rat_i64(8) * &m * &sigma * &sigma * &sigma * &sigma),
    );
    let res_harm = stationary_schrod_residual(&m, &hbar, &v_harm, &a_gauss);
    assert!(res_harm.coeffs.iter().all(qi_is_zero));

    // 4. Finite integer Dirichlet variation identity
    for (ap, ac, an, e) in [(-3i128, 5, 2, 4), (0, 0, 0, -2), (7, 14, 21, 3)] {
        let diff = local_dirichlet(ap, ac + e, an) - local_dirichlet(ap, ac, an);
        let lap = discrete_laplacian(ap, ac, an);
        assert_eq!(diff, -2 * e * lap + 2 * e * e);
    }
}

#[test]
fn phase_kernel_extensions_enforce_bounds_shapes_and_checked_arithmetic() {
    // Large i64 coefficients reduce cleanly mod p without i64 multiplication overflow.
    assert!(check_place_quad_instance(
        3,
        &[i64::MAX, i64::MAX - 3, i64::MAX - 6],
        &[0, 1, 1],
        &[i64::MIN, 0, i64::MAX],
        &[0, 0, 0],
        &[i64::MAX, i64::MIN, 5],
        &[0, 0, 0],
        &[i64::MIN, i64::MAX, 0],
    ));

    // Out-of-range cost c[x] >= m_mod, ragged QiMat, and i128 overflow panic cleanly.
    assert!(std::panic::catch_unwind(|| shift_cost_keeps_mass(2, 4, &[0, 4])).is_err());
    assert!(std::panic::catch_unwind(|| {
        let ragged = QiMat {
            n: 2,
            rows: vec![vec![qi_from_i64(1, 0)]],
        };
        let _ = ragged.adjoint();
    })
    .is_err());
    assert!(std::panic::catch_unwind(|| local_dirichlet(i128::MIN, i128::MAX, 0)).is_err());
    assert!(std::panic::catch_unwind(|| gauss_series(&rat_i64(0), 4)).is_err());
    assert!(std::panic::catch_unwind(|| {
        stationary_schrod_residual(
            &rat_i64(0),
            &rat_i64(1),
            &TruncSeriesQi::zero(4),
            &TruncSeriesQi::zero(4),
        )
    })
    .is_err());
    assert!(std::panic::catch_unwind(|| {
        stationary_schrod_residual(
            &rat_i64(1),
            &rat_i64(1),
            &TruncSeriesQi::zero(1),
            &TruncSeriesQi::zero(5),
        )
    })
    .is_err());
}
