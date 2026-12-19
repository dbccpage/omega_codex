use paper_012_gr_sr_gm_bell::{
    apply_origin_gauge, bearing_inertial_closest, bearing_twirled_closest, bilinear_lift,
    centered_roundtrip_delay_sq, chsh_value, cm_p03_predicted_d45_sq, cycle_antisym_sum, det2,
    exp04_triangle_relay_bound, isotropic_signed_mass_min, j0_algebraic_residual,
    j_delta_consistent_k012, j_delta_predict_k2, kron2, max_deterministic_chsh,
    op10_adjustable_flat_record, op10_fixed_flat_record, op10_flat_with_drift_record,
    op10_metric_record, phase_second_diff, pr_box_prob, pr_signed_weight, rejects_bounded_drift,
    relay_dominance_residual, second_difference, slope_cycle_holonomy, trace4, trace_prod4,
    twirled_accel_sq_at_closest, unbounded_drift_fit, verify_no_signaling, y_kron_y, Mat2, Rat,
    RswEdge,
};

fn r(n: i128, d: i128) -> Rat {
    Rat::new(n, d).unwrap()
}

#[test]
fn op06_origin_gauge_preserves_r_s_and_cycle_holonomy() {
    let a1 = Rat::from_int(1);
    let a2 = Rat::from_int(2);
    let a3 = Rat::from_int(3);
    let b12 = Rat::from_int(5);
    let b21 = Rat::from_int(1);
    let b23 = Rat::from_int(7);
    let b32 = Rat::from_int(-2);
    let b31 = Rat::from_int(4);
    let b13 = Rat::from_int(3);

    let e12 = RswEdge::from_affine(a1, a2, b12, b21).unwrap();
    let e23 = RswEdge::from_affine(a2, a3, b23, b32).unwrap();
    let e31 = RswEdge::from_affine(a3, a1, b31, b13).unwrap();

    // Non-trivial origin gauge shifts (h1, h2, h3) = (3, -5, 11).
    let (h1, h2, h3) = (Rat::from_int(3), Rat::from_int(-5), Rat::from_int(11));
    let g12 = apply_origin_gauge(a1, a2, b12, b21, h1, h2).unwrap();
    let g23 = apply_origin_gauge(a2, a3, b23, b32, h2, h3).unwrap();
    let g31 = apply_origin_gauge(a3, a1, b31, b13, h3, h1).unwrap();

    assert_eq!(e12.r_ij, g12.r_ij);
    assert_eq!(e12.s_ij, g12.s_ij);
    assert_eq!(g12.w_ij, e12.w_ij + h2 - h1);
    assert_eq!(
        slope_cycle_holonomy(&[e12.r_ij, e23.r_ij, e31.r_ij]),
        Rat::ONE
    );
    assert_eq!(
        cycle_antisym_sum(&[e12.w_ij, e23.w_ij, e31.w_ij]),
        cycle_antisym_sum(&[g12.w_ij, g23.w_ij, g31.w_ij])
    );
}

#[test]
fn op06_slope_holonomy_and_relay_dominance_obstructions() {
    // Non-unit slope cycle R_12 * R_23 * R_31 = 2 * 3 * (1/5) = 6/5 != 1.
    let hol = slope_cycle_holonomy(&[Rat::from_int(2), Rat::from_int(3), r(1, 5)]);
    assert_ne!(hol, Rat::ONE);
    assert_eq!(hol, r(6, 5));

    // OP-06 acceptance witness: W_13 = 2/3 < 17/24 => residual = -1/24.
    let res = relay_dominance_residual(r(2, 3), r(17, 24));
    assert_eq!(res, r(-1, 24));
}

#[test]
fn op06_hidden_null_residual_block_determinant() {
    // CM-P-03: base (D12^2, D13^2, D23^2) = (9, 16, 25) -> B^(1) = diag(9, 16).
    assert_eq!(bilinear_lift(Rat::from_int(9), Rat::from_int(9), Rat::ZERO), Rat::from_int(9));
    assert_eq!(bilinear_lift(Rat::from_int(16), Rat::from_int(16), Rat::ZERO), Rat::from_int(16));
    assert_eq!(
        bilinear_lift(Rat::from_int(9), Rat::from_int(16), Rat::from_int(25)),
        Rat::ZERO
    );
    // Cross-residual block [[0, 1], [1, 0]] has det = -1 (indefinite +1, -1).
    let d = det2(Rat::ZERO, Rat::ONE, Rat::ONE, Rat::ZERO);
    assert_eq!(d, Rat::from_int(-1));
}

#[test]
fn a16_second_difference_rejects_flat_inertial_record() {
    // EXP-09: (4, 4, 1) has second difference -3 < 0.
    assert_eq!(
        second_difference(Rat::from_int(4), Rat::from_int(4), Rat::from_int(1)),
        Rat::from_int(-3)
    );
    // Positive control: affine x(t) = 1 + 2t -> q(t) = (1, 9, 25) has second diff = 8 >= 0.
    assert_eq!(
        second_difference(Rat::from_int(1), Rat::from_int(9), Rat::from_int(25)),
        Rat::from_int(8)
    );
}

#[test]
fn op07_twirled_acceleration_nonzero_at_closest_approach() {
    // Rational Pythagorean triple: sin(theta) = 3/5, cos(theta) = 4/5, v = 3/5, b = 3.
    let accel_sq = twirled_accel_sq_at_closest(r(3, 5), Rat::from_int(3), r(3, 5), r(4, 5)).unwrap();
    // (81/625) / 9 * (16/25 + 25/9) = (9/625) * (769/225) = 769/15625 > 0.
    assert_eq!(accel_sq, r(769, 15625));
    assert!(accel_sq > Rat::ZERO);
}

#[test]
fn op08_chsh_deterministic_bound_and_isotropic_signed_mass() {
    // T-Q-01 / A-20: exhaustive bound over all 16 deterministic assignments.
    assert_eq!(max_deterministic_chsh(), 2);

    // PR box has S = 4 > 2.
    let s_pr = chsh_value(Rat::ONE, Rat::ONE, Rat::ONE, -Rat::ONE);
    assert_eq!(s_pr, Rat::from_int(4));

    // T-Q-02 / A-21: exact N* values from paper.md ledger A-21.
    assert_eq!(isotropic_signed_mass_min(Rat::from_int(4)).unwrap(), r(1, 2));
    assert_eq!(isotropic_signed_mass_min(r(12, 5)).unwrap(), r(1, 10));
    assert_eq!(isotropic_signed_mass_min(Rat::from_int(2)).unwrap(), Rat::ZERO);
    assert!(isotropic_signed_mass_min(r(3, 2)).is_err());
}

#[test]
fn op35_and_op09_tidal_phase_j0_and_j_delta_obstructions() {
    // J_0 witness: P_+(0) = 1, P_+(1) = 1/2 => Delta = 1 != 0.
    assert_eq!(j0_algebraic_residual(Rat::ONE, r(1, 2)), Rat::ONE);
    // J_0 positive control: constant P_+ = 1/2 => Delta = 0.
    assert_eq!(j0_algebraic_residual(r(1, 2), r(1, 2)), Rat::ZERO);

    // J_delta witness: P_+(0)=1, P_+(1)=1/2 predicts P_+(2)=0, contradicting observed 1/2.
    assert_eq!(j_delta_predict_k2(r(1, 2)), Rat::ZERO);
    assert!(!j_delta_consistent_k012(Rat::ONE, r(1, 2), r(1, 2)));
    assert!(j_delta_consistent_k012(Rat::ONE, r(1, 2), Rat::ZERO));
}

#[test]
fn op35_pr_box_no_signaling_and_signed_weights() {
    assert!(verify_no_signaling(pr_box_prob));

    // Correlators E_xy = sum_{a,b} (-1)^(a^b) p(a,b|x,y) -> (1, 1, 1, -1), S = 4.
    let mut e = [Rat::ZERO; 4];
    for x in 0..=1_u8 {
        for y in 0..=1_u8 {
            let mut sum = Rat::ZERO;
            for a in 0..=1_u8 {
                for b in 0..=1_u8 {
                    let sgn = if (a ^ b) == 0 { Rat::ONE } else { -Rat::ONE };
                    sum = sum + sgn * pr_box_prob(a, b, x, y);
                }
            }
            e[(2 * x + y) as usize] = sum;
        }
    }
    assert_eq!(e, [Rat::ONE, Rat::ONE, Rat::ONE, -Rat::ONE]);
    assert_eq!(chsh_value(e[0], e[1], e[2], e[3]), Rat::from_int(4));

    // Signed weights q = (1 + a0*b0 + a0*b1 + a1*b0 - a1*b1) / 16: 8x(3/16), 8x(-1/16).
    let vals = [-1_i128, 1_i128];
    let mut count_pos = 0;
    let mut count_neg = 0;
    let mut total = Rat::ZERO;
    let mut neg_mass = Rat::ZERO;
    let (mut e00, mut e01, mut e10, mut e11) = (Rat::ZERO, Rat::ZERO, Rat::ZERO, Rat::ZERO);
    for &a0 in &vals {
        for &a1 in &vals {
            for &b0 in &vals {
                for &b1 in &vals {
                    let q = pr_signed_weight(a0, a1, b0, b1);
                    if q == r(3, 16) {
                        count_pos += 1;
                    } else if q == r(-1, 16) {
                        count_neg += 1;
                        neg_mass = neg_mass + q.abs();
                    } else {
                        panic!("unexpected PR signed weight: {q}");
                    }
                    total = total + q;
                    e00 = e00 + q * Rat::from_int(a0 * b0);
                    e01 = e01 + q * Rat::from_int(a0 * b1);
                    e10 = e10 + q * Rat::from_int(a1 * b0);
                    e11 = e11 + q * Rat::from_int(a1 * b1);
                }
            }
        }
    }
    assert_eq!(count_pos, 8);
    assert_eq!(count_neg, 8);
    assert_eq!(total, Rat::ONE);
    assert_eq!(neg_mass, r(1, 2));
    assert_eq!([e00, e01, e10, e11], [Rat::ONE, Rat::ONE, Rat::ONE, -Rat::ONE]);
}

#[test]
fn op06_incomplete_four_cycle_gauge_invariance() {
    let a = [
        Rat::from_int(1),
        Rat::from_int(2),
        Rat::from_int(3),
        Rat::from_int(5),
    ];
    let bs = [
        (Rat::from_int(4), Rat::from_int(2)),
        (Rat::from_int(7), Rat::from_int(-1)),
        (Rat::from_int(3), Rat::from_int(5)),
        (Rat::from_int(-2), Rat::from_int(6)),
    ];
    let u = [
        Rat::from_int(2),
        Rat::from_int(-3),
        Rat::from_int(5),
        Rat::from_int(7),
    ];
    let mut orig = Vec::new();
    let mut shifted = Vec::new();
    for i in 0..4 {
        let j = (i + 1) % 4;
        let e = RswEdge::from_affine(a[i], a[j], bs[i].0, bs[i].1).unwrap();
        let g = apply_origin_gauge(a[i], a[j], bs[i].0, bs[i].1, u[i], u[j]).unwrap();
        assert_eq!(e.r_ij, g.r_ij);
        assert_eq!(e.s_ij, g.s_ij);
        orig.push(e);
        shifted.push(g);
    }
    assert_eq!(
        slope_cycle_holonomy(&orig.iter().map(|e| e.r_ij).collect::<Vec<_>>()),
        Rat::ONE
    );
    assert_eq!(
        cycle_antisym_sum(&orig.iter().map(|e| e.w_ij).collect::<Vec<_>>()),
        cycle_antisym_sum(&shifted.iter().map(|e| e.w_ij).collect::<Vec<_>>())
    );
}

#[test]
fn op06_exp04_relay_bound_and_cm_p03_full_derivation() {
    let bound = exp04_triangle_relay_bound(Rat::from_int(3), Rat::from_int(4), Rat::from_int(5));
    assert_eq!(bound, Rat::from_int(2));
    for omega in 0..=2 {
        assert!(Rat::from_int(omega) <= bound);
    }
    assert!(Rat::from_int(3) > bound);

    let res = cm_p03_predicted_d45_sq();
    assert_eq!(res.b24, Rat::from_int(9));
    assert_eq!(res.b34, Rat::from_int(16));
    assert_eq!(res.b25, Rat::from_int(9));
    assert_eq!(res.b35, Rat::from_int(-16));
    assert_eq!(res.rho4, Rat::ZERO);
    assert_eq!(res.rho5, Rat::ZERO);
    assert_eq!(res.b45_pred, Rat::from_int(-7));
    assert_eq!(res.d45_sq_pred, Rat::from_int(64));
    assert_eq!(res.b45_obs, Rat::from_int(-6));
    assert_eq!(res.delta45, Rat::ONE);
    assert_eq!(res.residual_block_det, Rat::from_int(-1));
}

#[test]
fn op07_bearing_separation_and_stage6_cm4_symmetry_check() {
    let (s, c) = (r(3, 5), r(4, 5));
    let n_in = bearing_inertial_closest();
    let n_tw = bearing_twirled_closest(s, c);
    let norm_sq = |v: [Rat; 3]| v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
    assert_eq!(norm_sq(n_in), Rat::ONE);
    assert_eq!(norm_sq(n_tw), Rat::ONE);
    assert_ne!(n_in[2], n_tw[2]);
    assert_eq!(n_tw[2], r(4, 5));
    assert!(twirled_accel_sq_at_closest(r(3, 5), Rat::from_int(3), s, c).unwrap() > Rat::ZERO);

    // Centered round-trip delay L(m)^2 = 4(v^2 m^2 + b^2) is symmetric in m and L(0)^2 = (2b)^2 = 36.
    let v = r(3, 5);
    let b = Rat::from_int(3);
    assert_eq!(
        centered_roundtrip_delay_sq(v, b, Rat::from_int(4)),
        centered_roundtrip_delay_sq(v, b, Rat::from_int(-4))
    );
    assert_eq!(centered_roundtrip_delay_sq(v, b, Rat::ZERO), Rat::from_int(36));

    // Stage 6 Countermodel #4 candidate formula 9/8 s + 15/8 sqrt(s^2 + 16) at s = +-3 (sqrt(25)=5):
    let cm4_pos = r(9, 8) * Rat::from_int(3) + r(15, 8) * Rat::from_int(5);
    let cm4_neg = r(9, 8) * Rat::from_int(-3) + r(15, 8) * Rat::from_int(5);
    assert_eq!(cm4_pos, r(102, 8));
    assert_eq!(cm4_neg, r(48, 8));
    assert_ne!(cm4_pos, cm4_neg);
}

#[test]
fn op08_real_local_tomography_failure_witness() {
    let z = Rat::ZERO;
    let p = Rat::ONE;
    let m = -Rat::ONE;
    let i2 = [[p, z], [z, p]];
    let x2 = [[z, p], [p, z]];
    let z2 = [[p, z], [z, m]];
    let real_paulis = [i2, x2, z2];

    let ii = kron2(&i2, &i2);
    let yy = y_kron_y();
    let quarter = r(1, 4);
    let mut rho0 = [[z; 4]; 4];
    let mut rho1 = [[z; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            rho0[i][j] = ii[i][j] * quarter;
            rho1[i][j] = (ii[i][j] + yy[i][j]) * quarter;
        }
    }
    assert_eq!(trace4(&rho0), Rat::ONE);
    assert_eq!(trace4(&rho1), Rat::ONE);

    for p_mat in &real_paulis {
        for q_mat in &real_paulis {
            let obs = kron2(p_mat, q_mat);
            assert_eq!(trace_prod4(&rho0, &obs), trace_prod4(&rho1, &obs));
        }
    }
    assert_eq!(trace_prod4(&rho0, &yy), Rat::ZERO);
    assert_eq!(trace_prod4(&rho1, &yy), Rat::ONE);
}

#[test]
fn op09_shift_invariance_and_drift_bounds() {
    let (p1, p2, p3, c) = (r(1, 3), r(5, 6), r(3, 2), r(7, 4));
    assert_eq!(
        phase_second_diff(p1, p2, p3),
        phase_second_diff(p1 + c, p2 + c, p3 + c)
    );
    // Linear law p(k) = p0 + d*k at equally spaced k, k+s, k+2s yields zero residual.
    let (p0, d, k, s) = (r(2, 5), r(3, 7), Rat::from_int(1), r(1, 2));
    assert_eq!(
        phase_second_diff(p0 + d * k, p0 + d * (k + s), p0 + d * (k + Rat::from_int(2) * s)),
        Rat::ZERO
    );
    // Bounded-drift rejection check: |R| = 1/2 rejects eps = 1/8 (1/2 > 1/4), not eps = 1/3 (1/2 <= 2/3).
    let res = r(-1, 2);
    assert!(rejects_bounded_drift(res, r(1, 8)));
    assert!(!rejects_bounded_drift(res, r(1, 3)));
    // Unbounded drift reproduces any target observation.
    let target = r(11, 13);
    let baseline = r(2, 5);
    assert_eq!(baseline + unbounded_drift_fit(target, baseline), target);
}

#[test]
fn op10_one_loop_joint_discriminator() {
    assert_eq!(Mat2::ROT90.apply([1, 0]), [0, 1]);
    assert_ne!(Mat2::ROT90.apply([1, 0]), [1, 0]);

    let m = op10_metric_record();
    let f0 = op10_fixed_flat_record();
    let fd = op10_flat_with_drift_record(1);
    let fa = op10_adjustable_flat_record(Mat2::ROT90, 1);

    assert_ne!(m, f0);
    assert_ne!(m, fd);
    assert_eq!(fd.phase_quarter_pi, m.phase_quarter_pi);
    assert_ne!(fd.holonomy, m.holonomy);
    assert_eq!(m, fa);
}

