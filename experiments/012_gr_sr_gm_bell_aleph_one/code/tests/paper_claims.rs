use paper_012_gr_sr_gm_bell::{
    apply_origin_gauge, bilinear_lift, chsh_value, cycle_antisym_sum, det2,
    isotropic_signed_mass_min, j0_algebraic_residual, j_delta_consistent_k012, j_delta_predict_k2,
    max_deterministic_chsh, relay_dominance_residual, second_difference, slope_cycle_holonomy,
    twirled_accel_sq_at_closest, Rat, RswEdge,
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

