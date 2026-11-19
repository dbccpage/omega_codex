//! Exact rational and cyclotomic-quotient checks for Test 1a (`DER-15000`, `DER-15001`,
//! `DER-15002`, `OWE-120`), Rust module
//! `omega_codex_kernels::spine::information::discrete_schrodinger_refinement`.
//!
//! Zero floating point; checked integer arithmetic and exact `BigRational` / `Cyclo4p` /
//! exact-Sturm rational isolating intervals (`<= 2^{-20}`).

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use omega_codex_kernels::spine::information::discrete_schrodinger_refinement::{
    audit_der15000_case, audit_der15001_prime, audit_der15002_first_quadrant,
    audit_der15002_rational_gap, audit_out_of_band_sampling, audit_shrinking_gap_rational_family,
    cancellation_gap_bound, cayley1, certify_small_angle_root_p, ck_add_usize, ck_mul_usize,
    ck_sub_usize, dense_k_n4_mat,
    fourier_mode_n4, mean_norm_sq, mutant_gapless_cancellation_refused,
    mutant_omitted_factor_two_fails, mutant_reversed_fourier_sign_fails,
    mutant_unnormalized_k_violates_unitarity, pow2_bigint, rat_frac, rat_i64, rat_pow, rat_usize,
    Cyclo4p, GaussMat, GaussRat, RatInterval, Refused,
};

#[test]
fn der15000_cayley_time_and_spatial_doubling_and_one_mode() {
    // Test multiple periodic grids and step counts with nontrivial complex states.
    let configs: &[(usize, usize, i64, i64, i64, i64)] = &[
        (4, 1, 1, 1, 1, 8),
        (4, 2, 2, 1, 1, 4),
        (6, 2, 3, 2, 1, 5),
        (8, 2, 1, 1, 1, 16),
    ];
    for &(n_coarse, steps, l_num, l_den, t_num, t_den) in configs {
        let box_len = rat_frac(l_num, l_den).expect("L");
        let elapsed_t = rat_frac(t_num, t_den).expect("T");
        let n_fine = 2 * n_coarse;
        let f_fine: Vec<GaussRat> = (0..n_fine)
            .map(|k| {
                let re = rat_frac((k as i64) + 1, (n_fine as i64) + 2).expect("re");
                let im = rat_frac(((k * k) % 5) as i64 - 2, 7).expect("im");
                GaussRat::new(re, im)
            })
            .collect();
        let v_probe: Vec<GaussRat> = (0..n_coarse)
            .map(|j| {
                GaussRat::new(
                    rat_frac((j as i64) - 1, 3).expect("vre"),
                    rat_frac((j as i64) + 2, 5).expect("vim"),
                )
            })
            .collect();

        let rep = audit_der15000_case(n_coarse, steps, &box_len, &elapsed_t, &f_fine, &v_probe)
            .expect("audit_der15000_case");
        assert_eq!(rep.norm_before, rep.norm_after, "exact norm keeping");
        assert!(rep.midpoint_variation_zero, "fixed-chord midpoint stationarity");
        assert!(
            rep.taylor_err <= rep.taylor_bound,
            "one-step Taylor remainder <= tau^6 E_N(H_N^3 psi)/16"
        );
        assert!(
            rep.time_double_err <= rep.time_double_bound,
            "time doubling <= T^6 B_3 / (256 M^4)"
        );
        assert!(
            rep.stencil_identity_exact,
            "H_N R - R H_{{2N}} = -((L/N)^2 / 8) R H_{{2N}}^2"
        );
        assert!(
            rep.restriction_norm_ratio_le_two,
            "E_N(R f) <= 2 E_{{2N}}(f)"
        );
        assert!(
            rep.spatial_double_err <= rep.spatial_double_bound,
            "spatial doubling <= T^2 L^4 B_2 / (32 N^4)"
        );
    }

    // 1-mode rational substep inequality: 16 * |c(a) c(b) - c(a+b)|^2 <= (a b (a+b))^2
    // and Taylor enclosure: 16 * |c(a) - (1 - i a - a^2/2)|^2 <= a^6.
    let samples: &[BigRational] = &[
        rat_i64(0),
        rat_frac(1, 16).expect("1/16"),
        rat_frac(1, 3).expect("1/3"),
        rat_frac(-2, 5).expect("-2/5"),
        rat_frac(7, 4).expect("7/4"),
        rat_i64(3),
    ];
    for a in samples {
        let ca = cayley1(a).expect("c(a)");
        assert_eq!(ca.norm_sq(), BigRational::one(), "|c(a)|^2 == 1");
        let taylor = GaussRat::new(BigRational::one() - a * a / rat_i64(2), -a);
        let t_err = ca.sub(&taylor).norm_sq();
        assert!(rat_i64(16) * t_err <= rat_pow(a, 6), "1-mode Taylor bound");
        for b in samples {
            let cb = cayley1(b).expect("c(b)");
            let cab = cayley1(&(a + b)).expect("c(a+b)");
            let lhs = rat_i64(16) * ca.mul(&cb).sub(&cab).norm_sq();
            let ab_sum = a * b * (a + b);
            let rhs = &ab_sum * &ab_sum;
            assert!(lhs <= rhs, "1-mode substep inequality");
        }
    }
}

#[test]
fn der15001_n4_degeneracy_and_cyclotomic_primes_5_7_11_13_17() {
    // 1. Degenerate N = 4, a = 1, z = i over GaussRat.
    let k4 = dense_k_n4_mat();
    let e0 = vec![
        GaussRat::one(),
        GaussRat::zero(),
        GaussRat::zero(),
        GaussRat::zero(),
    ];
    let col0 = k4.mul_vec(&e0).expect("col0");
    assert_eq!(
        col0,
        vec![
            GaussRat::one(),
            GaussRat::i_unit(),
            GaussRat::one(),
            GaussRat::i_unit()
        ]
    );
    let chi0 = fourier_mode_n4(0);
    let chi1 = fourier_mode_n4(1);
    let chi2 = fourier_mode_n4(2);
    let chi3 = fourier_mode_n4(3);
    let zero4 = vec![GaussRat::zero(); 4];
    assert_eq!(k4.mul_vec(&chi1).expect("K chi1"), zero4);
    assert_eq!(k4.mul_vec(&chi3).expect("K chi3"), zero4);
    let eig0 = GaussRat::new(rat_i64(2), rat_i64(2));
    let eig2 = GaussRat::new(rat_i64(2), rat_i64(-2));
    assert_eq!(
        k4.mul_vec(&chi0).expect("K chi0"),
        chi0.iter().map(|c| eig0.mul(c)).collect::<Vec<_>>()
    );
    assert_eq!(
        k4.mul_vec(&chi2).expect("K chi2"),
        chi2.iter().map(|c| eig2.mul(c)).collect::<Vec<_>>()
    );
    assert_ne!(
        mean_norm_sq(&k4.mul_vec(&chi1).expect("K chi1")).expect("norm"),
        mean_norm_sq(&chi1).expect("norm")
    );
    // No positive power K^m (m in 1..=8) is a scalar multiple of I.
    let mut k_pow = k4.clone();
    for _m in 1..=8 {
        let on_chi0 = k_pow.mul_vec(&chi0).expect("K^m chi0");
        let on_chi1 = k_pow.mul_vec(&chi1).expect("K^m chi1");
        assert!(!on_chi0[0].is_zero(), "K^m chi0 nonzero");
        assert_eq!(on_chi1, zero4, "K^m chi1 stays zero");
        k_pow = k_pow.mul_mat(&k4).expect("K^{m+1}");
    }

    // 2. Odd primes p in {5, 7, 11, 13, 17}: exact Q[w]/Phi_{4p}(w) + certified Sturm intervals.
    let max_width = BigRational::new(BigInt::one(), pow2_bigint(20));
    let bound_3_32 = rat_frac(3, 32).expect("3/32");
    let bound_29_32 = rat_frac(29, 32).expect("29/32");
    let bound_113_160 = rat_frac(113, 160).expect("113/160");
    let reg_cap = rat_frac(16, 25).expect("16/25") * rat_pow(&rat_i64(64), 6);
    let fixed_time_floor = rat_frac(9, 640_000).expect("9/640000");

    for p in [5usize, 7, 11, 13, 17] {
        let rep = audit_der15001_prime(p).expect("audit_der15001_prime");
        assert!(rep.i_sq_eq_neg_one, "p={p}: i^2 = -1 and conj(i) = -i");
        assert!(rep.z_pow_p_eq_one, "p={p}: z^p = 1 and z * conj(z) = 1");
        assert!(rep.z_sum_eq_zero, "p={p}: sum z^r = 0");
        assert!(rep.gauss_norm_all_a_eq_p, "p={p}: G * conj(G) = p");
        assert!(rep.dense_v_eigenvalues_exact, "p={p}: V chi_k exact");
        assert!(rep.dense_v_pow_p_eq_id, "p={p}: V^p = I");

        // Rough site-mass negative on delta_0 at L = 1, tau = 1/(4 p^2).
        assert_eq!(
            rep.rough_dense_site0_mass,
            rat_frac(1, p as i64).expect("1/p"),
            "p={p}: dense site-0 mass == 1/p"
        );
        assert!(
            rep.rough_cayley_diff_norm_sq <= bound_3_32,
            "p={p}: ||(U - I) delta_0||^2 <= 3/32"
        );
        assert!(
            rep.rough_cayley_site0_mass >= bound_29_32,
            "p={p}: |(U delta_0)_0|^2 >= 29/32"
        );
        assert!(
            rep.rough_discrepancy >= bound_113_160,
            "p={p}: site-0 discrepancy >= 113/160"
        );

        // Certified rational isolating intervals of width <= 2^{-20}.
        assert!(
            rep.root_cert.w_box.re.width() <= max_width
                && rep.root_cert.w_box.im.width() <= max_width
                && rep.root_cert.z_box.re.width() <= max_width
                && rep.root_cert.z_box.im.width() <= max_width,
            "p={p}: isolating box widths <= 2^{{-20}}"
        );
        assert!(
            rep.root_cert.lambda_box.lo() >= &BigRational::one()
                && rep.root_cert.lambda_box.hi() <= &rat_i64(64),
            "p={p}: 1 <= lambda <= 64"
        );
        assert!(
            rep.smooth_regularity_box.hi() <= &reg_cap,
            "p={p}: E_p(H_p^3 psi) <= (16/25) 64^6"
        );

        // Smooth one-slice positive: 0 <= P(V psi) - P(U psi) <= 18432 / (625 p^2).
        assert!(
            rep.smooth_one_slice_diff_box.lo() >= &BigRational::zero(),
            "p={p}: one-slice P(V psi) - P(U psi) >= 0"
        );
        assert!(
            rep.smooth_one_slice_diff_box.hi() <= &rep.smooth_one_slice_bound,
            "p={p}: one-slice P(V psi) - P(U psi) <= 18432/(625 p^2)"
        );

        // Smooth fixed-time M = p^2 negative: P(V^{p^2} psi) == 0 vs P(U^{p^2} psi) >= 9/640000.
        assert_eq!(rep.smooth_fixed_time_dense_prob, BigRational::zero());
        assert!(
            rep.smooth_fixed_time_cayley_prob_box.lo() >= &fixed_time_floor,
            "p={p}: P(U^{{p^2}} psi) >= 9/640000"
        );
    }

    // 3. Odd-grid out-of-band sampling negative for odd N >= 3.
    let expected_pf = rat_frac(1, 50).expect("1/50");
    let expected_pg = rat_frac(49, 50).expect("49/50");
    let expected_err = rat_frac(12, 25).expect("12/25");
    for n in [3usize, 5, 7, 9, 11] {
        let (pf, pg, err) = audit_out_of_band_sampling(n).expect("out-of-band");
        assert_eq!(pf, expected_pf);
        assert_eq!(pg, expected_pg);
        assert_eq!(err, expected_err);
    }
}

#[test]
fn der15002_explicit_gap_cancellation_and_first_quadrant_countermodel() {
    // Rational unit-circle points (Pythagorean triples + i) checking explicit-gap bound.
    let unit_points = [
        GaussRat::i_unit(),
        GaussRat::new(rat_frac(3, 5).expect("3/5"), rat_frac(4, 5).expect("4/5")),
        GaussRat::new(rat_frac(5, 13).expect("5/13"), rat_frac(12, 13).expect("12/13")),
        GaussRat::new(rat_frac(8, 17).expect("8/17"), rat_frac(15, 17).expect("15/17")),
    ];
    for z in &unit_points {
        for &(s0, d, k) in &[(0usize, 1usize, 1usize), (1, 1, 5), (2, 2, 7), (3, 1, 12)] {
            let gap = z.pow(d).sub(&GaussRat::one()).norm_sq();
            let half_gap = &gap / rat_i64(2);
            let rep = audit_der15002_rational_gap(z, s0, d, k, &half_gap).expect("gap audit");
            assert!(rep.telescoping_exact, "(q - 1) D = z^s0 (q^K - 1)");
            assert!(rep.parallelogram_eq_four, "|(q - 1) D|^2 + |q^K + 1|^2 = 4");
            assert!(
                rep.norm_d_over_k_sq <= rep.gap_bound,
                "|D / K|^2 <= 4 / (g K^2)"
            );
        }
    }

    // First-quadrant countermodel N = 4K, d = 1 across K in {1, 2, 3, 4, 5, 8, 16}.
    let half = rat_frac(1, 2).expect("1/2");
    for k in [1usize, 2, 3, 4, 5, 8, 16] {
        let rep = audit_der15002_first_quadrant(k).expect("first quadrant");
        assert_eq!(rep.n, 4 * k);
        assert!(rep.all_first_quadrant, "K={k}: all z^j in first quadrant");
        assert!(
            rep.norm_d_over_k_sq_box.lo() >= &half,
            "K={k}: |D / K|^2 >= 1/2"
        );
        let gap_cap = rat_i64(4) / rat_usize(k * k);
        assert!(
            rep.gap_z_minus_1_sq_box.hi() <= &gap_cap,
            "K={k}: |z - 1|^2 <= 4 / K^2"
        );
    }
}

#[test]
fn rust_oracle_mutation_controls_and_typed_refusals() {
    // 4 required killed Rust oracle mutation classes:
    // M1: unnormalized K instead of V = K conj(G) / p.
    for p in [5usize, 7, 11, 13, 17] {
        assert!(
            mutant_unnormalized_k_violates_unitarity(p, 1).expect("M1"),
            "M1 killed at p={p}"
        );
    }
    // M2: reversed Fourier multiplier sign on V.
    for p in [5usize, 7, 11, 13, 17] {
        assert!(
            mutant_reversed_fourier_sign_fails(p, 1).expect("M2"),
            "M2 killed at p={p}"
        );
    }
    // M3: omitted factor 2 in E_N(R f) <= 2 E_{2N}(f).
    for n in [4usize, 6, 8, 12] {
        assert!(
            mutant_omitted_factor_two_fails(n).expect("M3"),
            "M3 killed at N={n}"
        );
    }
    // M4: gapless cancellation division without g > 0.
    for k in [1usize, 2, 5, 16] {
        assert!(
            mutant_gapless_cancellation_refused(k).expect("M4"),
            "M4 killed at K={k}"
        );
    }

    // Typed Refused paths (zero panics).
    assert_eq!(
        ck_add_usize(usize::MAX, 1, "test"),
        Err(Refused::Overflow {
            op: "checked_add",
            context: "test"
        })
    );
    assert_eq!(
        ck_sub_usize(0, 1, "test"),
        Err(Refused::Overflow {
            op: "checked_sub",
            context: "test"
        })
    );
    assert_eq!(
        ck_mul_usize(usize::MAX, 2, "test"),
        Err(Refused::Overflow {
            op: "checked_mul",
            context: "test"
        })
    );
    assert_eq!(
        cancellation_gap_bound(&BigRational::zero(), 4),
        Err(Refused::NonPositiveGap)
    );
    assert_eq!(
        audit_der15001_prime(4),
        Err(Refused::InvalidPrime { p: 4 })
    );
    assert_eq!(
        audit_der15001_prime(9),
        Err(Refused::InvalidPrime { p: 9 })
    );
    assert_eq!(
        RatInterval::new(rat_i64(2), rat_i64(1)),
        Err(Refused::InvalidInterval)
    );
    let singular = GaussMat::new(
        2,
        vec![
            vec![GaussRat::one(), GaussRat::one()],
            vec![GaussRat::one(), GaussRat::one()],
        ],
    )
    .expect("valid 2x2 GaussMat");
    assert_eq!(singular.invert(), Err(Refused::SingularMatrix { col: 1 }));

    // Review boundary regressions: malformed GaussMat, malformed Cyclo4p, k = 0 refusal,
    // and shrinking-gap Q(i) positive control.
    assert_eq!(
        GaussMat::new(1, vec![]),
        Err(Refused::DimensionMismatch {
            expected: 1,
            actual: 0,
        })
    );
    assert_eq!(
        GaussMat::new(0, vec![]),
        Err(Refused::NonPositiveParameter { name: "GaussMat::n" })
    );
    assert_eq!(
        Cyclo4p::from_coeffs_checked(5, vec![BigRational::zero()]),
        Err(Refused::DimensionMismatch {
            expected: 8,
            actual: 1,
        })
    );
    assert_eq!(
        mutant_gapless_cancellation_refused(0),
        Err(Refused::NonPositiveParameter { name: "K" })
    );
    for m in [1usize, 2, 3, 4, 5, 8] {
        let sg = audit_shrinking_gap_rational_family(m).expect("shrinking gap Q(i) family");
        assert!(sg.decay_bounds_hold, "m={m}: shrinking gap still decays");
    }
    assert_eq!(fourier_mode_n4(usize::MAX), fourier_mode_n4(usize::MAX % 4));
    let max_width = BigRational::new(BigInt::one(), pow2_bigint(20));
    for p in [53usize, 97] {
        let cert = certify_small_angle_root_p(p, 20).expect("certify_small_angle_root_p");
        assert!(
            cert.w_box.re.width() <= max_width
                && cert.w_box.im.width() <= max_width
                && cert.z_box.re.width() <= max_width
                && cert.z_box.im.width() <= max_width,
            "p={p}: all four certified component widths must satisfy <= 2^{{-20}}"
        );
    }
}
