//! Ports of the quantum-supplement tests in code/python/tests:
//! unit/test_quantum_supplements_unit.py, integration/test_m5_quantum_supplements_pipeline.py,
//! e2e/test_e2e_m5_quantum_state_discrimination.py,
//! mutation/test_adversarial_m5_quantum_certificate_mutations.py, the quantum parts of
//! mutation/test_tier5_adversarial_core_supplements.py,
//! mutation/test_adversarial_challenger_iter2_stress.py and
//! mutation/test_adversarial_challenger_stress_m5.py, and the root
//! tests/test_trotter_characteristic_polynomials.py for the ported Trotter script.
//! Float and bool injection tests have no Rust counterpart: the APIs take only
//! exact rational types. Tests marked "new" check code that the Python left untested
//! or that this port changed.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use omega_codex_kernels::wdp_quantum_supplements::capacity_bounds::pseudo_angle;
use omega_codex_kernels::wdp_quantum_supplements::trotter_poly::{
    characteristic_polynomial, closed_form_lambda_stag_m1, closed_form_lambda_stag_m2,
    evaluate_polynomial, fock_car_operators, mat_eye, mat_mul, mat_trace, matrix_nullity_shift,
    symmetric_inertia, trotter_characteristic_polynomial, QMatrix,
};
use omega_codex_kernels::wdp_quantum_supplements::*;

fn g(n: i64) -> Gq {
    Gq::int(n)
}
fn gr(n: i64, d: i64) -> Gq {
    Gq::real(q(n, d))
}
fn z() -> Gq {
    Gq::zero()
}
fn diag(entries: &[Gq]) -> GMatrix {
    let n = entries.len();
    (0..n)
        .map(|i| (0..n).map(|j| if i == j { entries[i].clone() } else { z() }).collect())
        .collect()
}
fn ket0() -> GMatrix {
    diag(&[g(1), g(0)])
}
fn ket1() -> GMatrix {
    diag(&[g(0), g(1)])
}
fn bi(n: i64) -> BigInt {
    BigInt::from(n)
}
fn pure_dm(amps: &[Gq]) -> GMatrix {
    amps.iter()
        .map(|a| amps.iter().map(|b| a * &b.conj()).collect())
        .collect()
}
fn scale_dm(m: &GMatrix, f: Q) -> GMatrix {
    gmat_scale(&Gq::real(f), m).unwrap()
}
fn add_dm(a: &GMatrix, b: &GMatrix) -> GMatrix {
    gmat_add(a, b).unwrap()
}
fn identity_dm(n: usize) -> GMatrix {
    scale_dm(&gmat_eye(n), Q::new(1.into(), (n as i64).into()))
}
fn code(r: &Outcome<impl std::fmt::Debug>) -> RefusalCode {
    r.as_ref().expect_err("expected a refusal").code
}

// Bell-state density matrices.
fn phi_plus() -> GMatrix {
    let h = gr(1, 2);
    vec![
        vec![h.clone(), z(), z(), h.clone()],
        vec![z(), z(), z(), z()],
        vec![z(), z(), z(), z()],
        vec![h.clone(), z(), z(), h],
    ]
}
fn phi_minus() -> GMatrix {
    let (h, m) = (gr(1, 2), gr(-1, 2));
    vec![
        vec![h.clone(), z(), z(), m.clone()],
        vec![z(), z(), z(), z()],
        vec![z(), z(), z(), z()],
        vec![m, z(), z(), h],
    ]
}
fn psi_plus() -> GMatrix {
    let h = gr(1, 2);
    vec![
        vec![z(), z(), z(), z()],
        vec![z(), h.clone(), h.clone(), z()],
        vec![z(), h.clone(), h, z()],
        vec![z(), z(), z(), z()],
    ]
}
fn psi_minus() -> GMatrix {
    let (h, m) = (gr(1, 2), gr(-1, 2));
    vec![
        vec![z(), z(), z(), z()],
        vec![z(), h.clone(), m.clone(), z()],
        vec![z(), m, h, z()],
        vec![z(), z(), z(), z()],
    ]
}
fn werner(p: Q, projector: &GMatrix) -> GMatrix {
    add_dm(&scale_dm(projector, p.clone()), &scale_dm(&identity_dm(4), Q::one() - p))
}
fn rot_state() -> GMatrix {
    // (3/5, 4/5) pure state.
    vec![vec![gr(9, 25), gr(12, 25)], vec![gr(12, 25), gr(16, 25)]]
}

fn assert_witness_ok(rho: &GMatrix, expected: Option<Q>) {
    let cert = construct_entanglement_witness(rho, 2, 2).unwrap();
    match expected {
        None => assert!(cert.witness.is_none() && !cert.is_entangled()),
        Some(v) => {
            let w = cert.witness.as_ref().expect("witness");
            assert_eq!(w.value, v);
            assert!(gmat_is_hermitian(&w.w));
            for k in 0..4 {
                assert!(!w.w[k][k].re.is_negative() && w.w[k][k].im.is_zero());
            }
            assert_eq!(gmat_trace(&gmat_mul(&w.w, rho).unwrap()).unwrap().re, v);
            assert_eq!(verify_entanglement_witness(rho, &w.w, 2, 2, None), Ok(true));
            assert_eq!(
                verify_entanglement_witness(rho, &w.w, 2, 2, Some(&w.ppt_psd_witness)),
                Ok(true)
            );
        }
    }
}

// ---------------------------------------------------------------- Helstrom

#[test]
fn helstrom_bound_orthogonal_states() {
    let cert = compute_helstrom_bound(&ket0(), &ket1(), &q(1, 2)).unwrap();
    assert_eq!(cert.p_succ, q(1, 1));
    assert_eq!(cert.trace_distance, q(1, 1));
    assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
}

#[test]
fn helstrom_bound_identical_states() {
    let cert = compute_helstrom_bound(&ket0(), &ket0(), &q(1, 2)).unwrap();
    assert_eq!(cert.p_succ, q(1, 2));
    assert_eq!(cert.trace_distance, q(0, 1));
}

#[test]
fn helstrom_unequal_priors_nondiagonal_states_with_diagonal_delta() {
    let rho = vec![vec![gr(1, 2), gr(1, 2)], vec![gr(1, 2), gr(1, 2)]];
    let sigma = vec![vec![gr(1, 2), gr(1, 4)], vec![gr(1, 4), gr(1, 2)]];
    let cert = compute_helstrom_bound(&rho, &sigma, &q(1, 3)).unwrap();
    assert_eq!(cert.trace_distance, q(1, 4));
    assert_eq!(cert.p_succ, q(2, 3));
    assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
    let mut bad = cert.clone();
    bad.trace_distance = q(0, 1);
    assert_eq!(code(&verify_helstrom_certificate(&bad)), RefusalCode::CertificateMismatch);
}

#[test]
fn helstrom_prior_out_of_bounds_refused() {
    for p in [q(-1, 2), q(3, 2), q(2, 1)] {
        assert_eq!(code(&compute_helstrom_bound(&ket0(), &ket1(), &p)), RefusalCode::InvalidInput);
    }
}

#[test]
fn helstrom_input_refusals() {
    let ragged = vec![vec![g(1), g(0)], vec![g(0)]];
    assert_eq!(code(&compute_helstrom_bound(&ragged, &ket0(), &q(1, 2))), RefusalCode::InvalidInput);
    let non_herm = vec![vec![g(1), g(1)], vec![g(0), g(0)]];
    assert_eq!(code(&compute_helstrom_bound(&non_herm, &ket0(), &q(1, 2))), RefusalCode::InvalidInput);
    // New: 3x3 non-diagonal difference is outside the exact scope.
    let a = pure_dm(&[gr(1, 1), z(), z()]);
    let b = pure_dm(&[z(), gr(3, 5), gr(4, 5)]);
    let mixed = add_dm(&scale_dm(&a, q(1, 2)), &scale_dm(&b, q(1, 2)));
    assert_eq!(code(&compute_helstrom_bound(&mixed, &a, &q(1, 2))), RefusalCode::Unbounded);
}

#[test]
fn helstrom_exact_boundary_conditions() {
    for (p, expected) in [
        (q(1, 2), q(1, 2)),
        (q(1, 3), q(2, 3)),
        (q(3, 4), q(3, 4)),
        (q(0, 1), q(1, 1)),
        (q(1, 1), q(1, 1)),
    ] {
        let cert = compute_helstrom_bound(&ket0(), &ket0(), &p).unwrap();
        assert_eq!(cert.trace_distance, q(0, 1));
        assert_eq!(cert.p_succ, expected);
        assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
    }
    let cert = compute_helstrom_bound(&ket0(), &ket1(), &q(1, 2)).unwrap();
    assert_eq!((cert.trace_distance.clone(), cert.p_succ.clone()), (q(1, 1), q(1, 1)));
    let rho_rot = rot_state();
    let sigma_rot = vec![vec![gr(16, 25), gr(-12, 25)], vec![gr(-12, 25), gr(9, 25)]];
    let cert = compute_helstrom_bound(&rho_rot, &sigma_rot, &q(1, 2)).unwrap();
    assert_eq!((cert.trace_distance.clone(), cert.p_succ.clone()), (q(1, 1), q(1, 1)));
    assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
    let cert = compute_helstrom_bound(&ket0(), &rho_rot, &q(1, 2)).unwrap();
    assert_eq!((cert.trace_distance.clone(), cert.p_succ.clone()), (q(4, 5), q(9, 10)));
    assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
}

#[test]
fn tampered_helstrom_certificate_refused() {
    let cert = HelstromCertificate {
        p: q(1, 2),
        rho: ket0(),
        sigma: ket1(),
        delta: diag(&[gr(1, 2), gr(-1, 2)]),
        pi_plus: ket0(),
        pi_minus: ket0(),
        p_succ: q(1, 1),
        trace_distance: q(1, 1),
    };
    assert_eq!(code(&verify_helstrom_certificate(&cert)), RefusalCode::CertificateMismatch);
}

#[test]
fn helstrom_suboptimal_and_invalid_measurement_mutations_refused() {
    let valid = compute_helstrom_bound(&ket0(), &ket1(), &q(1, 2)).unwrap();
    assert_eq!(verify_helstrom_certificate(&valid), Ok(true));
    let mut sub = valid.clone();
    sub.pi_plus = gmat_zeros(2, 2);
    sub.pi_minus = gmat_eye(2);
    sub.p_succ = q(1, 2);
    assert_eq!(code(&verify_helstrom_certificate(&sub)), RefusalCode::CertificateMismatch);
    let mut invalid = valid.clone();
    invalid.pi_plus = diag(&[g(2), g(0)]);
    invalid.pi_minus = diag(&[g(-1), g(1)]);
    invalid.p_succ = q(3, 2);
    assert_eq!(code(&verify_helstrom_certificate(&invalid)), RefusalCode::CertificateMismatch);
}

#[test]
fn quantum_supplements_end_to_end_pipeline() {
    let rho = ket0();
    let sigma = rot_state();
    let cert = compute_helstrom_bound(&rho, &sigma, &q(1, 2)).unwrap();
    assert!(cert.p_succ >= q(1, 2) && cert.p_succ <= q(1, 1));
    assert_eq!(verify_helstrom_certificate(&cert), Ok(true));
    let born = evaluate_born_difference(&rho, &sigma, &cert.pi_plus).unwrap();
    assert!(born.satisfies_bound);
    assert!(born.diff <= born.trace_distance_bound);
    let contract = verify_cptp_contractivity(&rho, &sigma, &[gmat_eye(2)]).unwrap();
    assert!(contract.contractive);
    assert_witness_ok(&phi_plus(), Some(q(-1, 2)));
    assert_witness_ok(&psi_minus(), Some(q(-1, 2)));
}

// ---------------------------------------------------------------- trace norms

#[test]
fn orthogonal_additivity_schatten_norms() {
    let rep = verify_orthogonal_additivity(&ket0(), &ket1()).unwrap();
    assert!(rep.orthogonal);
    assert!(rep.additive_schatten1);
    assert!(!rep.schatten2_additive);
    assert!(!rep.schatten_inf_additive);
    // New: computed rather than literal. Parallel matrices are additive in every norm.
    let rep = verify_orthogonal_additivity(&ket0(), &scale_dm(&ket0(), q(3, 1))).unwrap();
    assert!(!rep.orthogonal);
    assert!(rep.additive_schatten1 && rep.schatten2_additive && rep.schatten_inf_additive);
    // New: a non-Hermitian input is refused instead of raising.
    let non_herm = vec![vec![g(0), g(1)], vec![g(0), g(0)]];
    assert_eq!(code(&verify_orthogonal_additivity(&non_herm, &ket0())), RefusalCode::InvalidInput);
}

#[test]
fn schatten_norms_on_two_by_two() {
    // [[1, 2], [2, -2]] has eigenvalues 2 and -3.
    let m = vec![vec![g(1), g(2)], vec![g(2), g(-2)]];
    assert_eq!(schatten_1_norm_hermitian(&m), Ok(q(5, 1)));
    assert_eq!(schatten_2_norm_sq(&m), Ok(q(13, 1)));
    // [[1, 1], [1, 0]]: discriminant 5 is not a rational square.
    let irr = vec![vec![g(1), g(1)], vec![g(1), g(0)]];
    assert_eq!(code(&schatten_1_norm_hermitian(&irr)), RefusalCode::Unbounded);
}

#[test]
fn cptp_contractivity_identity_and_dephasing() {
    let rep = verify_cptp_contractivity(&ket0(), &ket1(), &[gmat_eye(2)]).unwrap();
    assert!(rep.contractive);
    assert_eq!(rep.output_dist, rep.input_dist);
    let h = gr(1, 2);
    let incomplete = vec![
        vec![vec![h.clone(), z()], vec![z(), h.clone()]],
        vec![vec![z(), h.clone()], vec![h, z()]],
    ];
    assert_eq!(
        code(&verify_cptp_contractivity(&ket0(), &ket1(), &incomplete)),
        RefusalCode::InvalidInput
    );
    let rep = verify_cptp_contractivity(&ket0(), &ket1(), &[ket0(), ket1()]).unwrap();
    assert!(rep.contractive && rep.output_dist <= rep.input_dist);
    // New: dephasing strictly contracts the distance between |0> and (3/5,4/5).
    let rep = verify_cptp_contractivity(&ket0(), &rot_state(), &[ket0(), ket1()]).unwrap();
    assert_eq!((rep.input_dist.clone(), rep.output_dist.clone()), (q(4, 5), q(16, 25)));
}

// ---------------------------------------------------------------- projectors

#[test]
fn davis_kahan_bound_on_diagonal_inputs() {
    let h1 = diag(&[g(1), g(0)]);
    let h2 = diag(&[g(1), gr(1, 10)]);
    assert_eq!(verify_davis_kahan_bound(&h1, &h2, &ket0(), &ket0(), &q(1, 2)), Ok(true));
    assert_eq!(code(&verify_davis_kahan_bound(&h1, &h2, &ket0(), &ket0(), &q(0, 1))), RefusalCode::InvalidInput);
    // New: P must commute with H.
    let plus = vec![vec![gr(1, 2), gr(1, 2)], vec![gr(1, 2), gr(1, 2)]];
    assert_eq!(code(&verify_davis_kahan_bound(&h1, &h2, &plus, &ket0(), &q(1, 2))), RefusalCode::InvalidInput);
    // Violated inequality for these inputs.
    let h3 = diag(&[gr(1, 10), g(0)]);
    assert_eq!(
        code(&verify_davis_kahan_bound(&diag(&[g(0), g(0)]), &h3, &ket0(), &ket1(), &q(1, 1))),
        RefusalCode::CertificateMismatch
    );
}

#[test]
fn spectral_projector_difference_reports() {
    let rep = spectral_projector_difference(&ket0(), &rot_state()).unwrap();
    // ket0 - rot_state = [[16/25, -12/25], [-12/25, -16/25]] has eigenvalues +-4/5.
    assert_eq!(rep.norm_1_diff, q(8, 5));
    assert!(rep.rank_preserved);
    let rep = spectral_projector_difference(&ket0(), &gmat_eye(2)).unwrap();
    assert!(!rep.rank_preserved);
    assert_eq!(code(&spectral_projector_difference(&scale_dm(&ket0(), q(2, 1)), &ket0())), RefusalCode::InvalidInput);
}

// ---------------------------------------------------------------- Born rule

#[test]
fn born_difference_bound() {
    let rep = evaluate_born_difference(&ket0(), &ket1(), &ket0()).unwrap();
    assert_eq!(rep.diff, q(1, 1));
    assert_eq!(rep.trace_distance_bound, q(1, 1));
    assert!(rep.satisfies_bound);
    let half_eye = scale_dm(&gmat_eye(2), q(1, 2));
    assert!(evaluate_born_difference(&ket0(), &ket1(), &half_eye).unwrap().satisfies_bound);
}

#[test]
fn born_rule_exact_bounds_and_invariants() {
    let rho_mixed = diag(&[gr(3, 4), gr(1, 4)]);
    assert_eq!(verify_state_effect_readout(&rho_mixed, &[ket0(), ket1()]), Ok(true));
    assert_eq!(code(&verify_state_effect_readout(&rho_mixed, &[ket0()])), RefusalCode::CertificateMismatch);
    let p_neg = diag(&[g(-1), g(0)]);
    let p_two = diag(&[g(2), g(1)]);
    assert_eq!(code(&verify_state_effect_readout(&rho_mixed, &[p_neg, p_two])), RefusalCode::CertificateMismatch);
    let hel = compute_helstrom_bound(&rho_mixed, &ket0(), &q(1, 2)).unwrap();
    let rep = evaluate_born_difference(&rho_mixed, &ket0(), &hel.pi_plus).unwrap();
    assert!(rep.satisfies_bound);
    assert_eq!(rep.diff, q(1, 4));
    assert_eq!(rep.trace_distance_bound, q(1, 4));
    let w = verify_readout_nonselection(&[gr(3, 5), gr(4, 5)]).unwrap();
    assert!(w.is_r2_unit && w.r4_differs);
    assert_eq!(w.r4_value, q(337, 625));
}

#[test]
fn readout_nonselection() {
    let w = verify_readout_nonselection(&[g(1), g(1)]).unwrap();
    assert!(w.is_r2_unit);
    assert_eq!(w.r4_value, q(1, 2));
    assert!(w.r4_differs);
    let w = verify_readout_nonselection(&[g(1), g(2)]).unwrap();
    assert!(w.is_r2_unit && w.r4_differs);
    assert_eq!(code(&verify_readout_nonselection(&[])), RefusalCode::InvalidInput);
    assert_eq!(code(&verify_readout_nonselection(&[z()])), RefusalCode::InvalidInput);
    // A single amplitude makes R4 = R2 = 1.
    assert!(!verify_readout_nonselection(&[Gq::i()]).unwrap().r4_differs);
}

// ---------------------------------------------------------------- unitaries

#[test]
fn pythagorean_unitary_and_reachability() {
    let u = pythagorean_unitary_2x2(&bi(3), &bi(4), &bi(5)).unwrap();
    let orbit = discrete_unitary_orbit(&u, &[g(1), g(0)], 2).unwrap();
    assert_eq!(orbit.len(), 3);
    let cert = check_ray_reachability(&[g(1), g(2)], &[g(1), g(0)]).unwrap();
    assert!(cert.reachable);
}

#[test]
fn pythagorean_rotation_maps_5_0_to_3_4_and_lean_correspondence() {
    let u = pythagorean_unitary_2x2(&bi(3), &bi(4), &bi(5)).unwrap();
    let f = vec![g(5), g(0)];
    let v = vec![g(3), g(4)];
    assert_eq!(discrete_unitary_orbit(&u, &f, 1).unwrap()[1], v);
    let cert = check_ray_reachability(&f, &v).unwrap();
    assert!(cert.reachable);
    assert_eq!((cert.norm_sq_1, cert.norm_sq_2, cert.ratio_sq), (q(25, 1), q(25, 1), q(1, 1)));

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf();
    let lean = std::fs::read_to_string(root.join("fm/lean/Math/WitnessedDifference/RationalUnitaryReachability.lean")).unwrap();
    let receipt = std::fs::read_to_string(root.join("dag/derivations/06_wdp/evidence/lean_receipts/wdp_rational_unitary_reachability_verification.json")).unwrap();
    assert!(receipt.contains("\"verified\": true"));
    let section = |key: &str| -> String {
        let start = receipt.find(key).unwrap_or_else(|| panic!("{key} missing"));
        let rest = &receipt[start..];
        rest[..rest.find(']').unwrap()].to_string()
    };
    assert!(!section("\"allowed_axioms\"").contains("Classical.choice"));
    for thm in [
        "gdivide_self",
        "equal_norm_unitary",
        "ray_reachable_iff_gaussian_norm",
        "reachability_from_two_squares",
        "pythagorean_rotation_maps_5_0_to_3_4",
    ] {
        assert!(!section(&format!("\"{thm}\": [")).contains("Classical.choice"));
    }
    assert!(lean.contains("RayReachable F f g ↔ ∃ a : GaussianRat, gnorm a = F.form f f / F.form g g"));
    assert!(lean.contains("RayReachable F f g ↔ RationalNormParity (F.form f f / F.form g g)"));
    assert!(!lean.contains("gnorm (hermitian F (vadd f (vneg v)) f) = 1"));
}

#[test]
fn pythagorean_unitary_conservation_and_reachability() {
    for (a, b, c) in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (-3, 4, 5), (3, -4, 5), (3, 4, -5)] {
        let u = pythagorean_unitary_2x2(&bi(a), &bi(b), &bi(c)).unwrap();
        assert_eq!(gmat_mul(&gmat_dagger(&u).unwrap(), &u).unwrap(), gmat_eye(2));
        assert_eq!(gmat_mul(&u, &gmat_dagger(&u).unwrap()).unwrap(), gmat_eye(2));
    }
    assert_eq!(code(&pythagorean_unitary_2x2(&bi(3), &bi(4), &bi(0))), RefusalCode::InvalidInput);
    assert_eq!(code(&pythagorean_unitary_2x2(&bi(3), &bi(4), &bi(6))), RefusalCode::CertificateMismatch);
    let u = pythagorean_unitary_2x2(&bi(3), &bi(4), &bi(5)).unwrap();
    let orbit = discrete_unitary_orbit(&u, &[g(1), g(0)], 20).unwrap();
    assert_eq!(orbit.len(), 21);
    for st in &orbit {
        assert_eq!(st[0].norm_sq() + st[1].norm_sq(), q(1, 1));
    }
    let psi0 = [g(1), g(0)];
    assert!(check_ray_reachability(&psi0, &[gr(3, 5), gr(4, 5)]).unwrap().reachable);
    assert!(check_ray_reachability(&psi0, &[g(1), g(1)]).unwrap().reachable);
    assert!(check_ray_reachability(&psi0, &[g(2), g(1)]).unwrap().reachable);
    assert!(!check_ray_reachability(&[g(1), g(0), g(0)], &[g(1), g(1), g(1)]).unwrap().reachable);
    assert!(!check_ray_reachability(&[g(1), g(0), g(0), g(0)], &[g(2), g(1), g(1), g(1)]).unwrap().reachable);
    // 9/1: 3 has even exponent; 21 = 3 * 7 does not; 49/9 does.
    assert!(check_ray_reachability(&[g(3), g(0)], &[g(1), g(0)]).unwrap().reachable);
    assert!(!verify_two_squares_reachability(&[g(1), g(0), g(0)], &[g(4), g(2), g(1)]).unwrap().reachable);
    assert!(check_ray_reachability(&[g(7), g(0)], &[g(3), g(0)]).unwrap().reachable);
    assert_eq!(code(&check_ray_reachability(&[g(1), g(0)], &[z(), z()])), RefusalCode::InvalidInput);
    let not_unitary = vec![vec![g(1), g(1)], vec![g(0), g(1)]];
    assert_eq!(code(&discrete_unitary_orbit(&not_unitary, &[g(1), g(0)], 2)), RefusalCode::CertificateMismatch);
}

// ---------------------------------------------------------------- entanglement

#[test]
fn partial_transpose_dimension_guard() {
    let r = partial_transpose_b(&gmat_eye(2), 2, 2);
    assert_eq!(code(&r), RefusalCode::InvalidInput);
    assert!(r.unwrap_err().message.contains("must match da * db"));
    // Involution, and |phi+> maps its coherence to the {1,2} block.
    let pt = partial_transpose_b(&phi_plus(), 2, 2).unwrap();
    assert_eq!(pt[1][2], gr(1, 2));
    assert_eq!(partial_transpose_b(&pt, 2, 2).unwrap(), phi_plus());
}

#[test]
fn entanglement_witness_all_bell_states() {
    for rho in [phi_plus(), phi_minus(), psi_plus(), psi_minus()] {
        assert_witness_ok(&rho, Some(q(-1, 2)));
    }
}

#[test]
fn entanglement_witness_werner_states() {
    let singlet = psi_minus();
    for p in [q(0, 1), q(1, 10), q(1, 5), q(1, 4), q(3, 10), q(1, 3), q(33, 100)] {
        assert_witness_ok(&werner(p, &singlet), None);
    }
    for p in [q(101, 300), q(7, 20), q(2, 5), q(1, 2), q(3, 5), q(3, 4), q(9, 10), q(1, 1)] {
        let expected = (Q::one() - qi(3) * &p) / qi(4);
        assert_witness_ok(&werner(p, &singlet), Some(expected));
    }
    assert_witness_ok(&werner(q(1, 2), &singlet), Some(q(-1, 8)));
    assert_witness_ok(&werner(q(1, 4), &phi_plus()), None);
    assert_witness_ok(&werner(q(3, 5), &phi_plus()), Some(q(-1, 5)));
}

#[test]
fn entanglement_witness_separable_states_no_false_positives() {
    let e = |i: usize| {
        let mut v = vec![z(); 4];
        v[i] = g(1);
        pure_dm(&v)
    };
    let h = gr(1, 2);
    let plus_plus = pure_dm(&[h.clone(), h.clone(), h.clone(), h.clone()]);
    let plus_minus = pure_dm(&[h.clone(), -&h, h.clone(), -&h]);
    let states = vec![
        e(0),
        e(1),
        e(2),
        e(3),
        plus_plus,
        plus_minus,
        add_dm(&scale_dm(&e(0), q(1, 2)), &scale_dm(&e(3), q(1, 2))),
        add_dm(&scale_dm(&e(1), q(3, 4)), &scale_dm(&e(2), q(1, 4))),
        identity_dm(4),
    ];
    for rho in &states {
        assert_witness_ok(rho, None);
    }
}

#[test]
fn entanglement_witness_complex_phases_and_pythagorean_states() {
    let (h, mi) = (gr(1, 2), Gq::new(q(0, 1), q(-1, 2)));
    let phi_i = vec![
        vec![h.clone(), z(), z(), mi.clone()],
        vec![z(), z(), z(), z()],
        vec![z(), z(), z(), z()],
        vec![mi.conj(), z(), z(), h.clone()],
    ];
    assert_witness_ok(&phi_i, Some(q(-1, 2)));
    let psi_i = vec![
        vec![z(), z(), z(), z()],
        vec![z(), h.clone(), mi.clone(), z()],
        vec![z(), mi.conj(), h, z()],
        vec![z(), z(), z(), z()],
    ];
    assert_witness_ok(&psi_i, Some(q(-1, 2)));
    let pyth = pure_dm(&[gr(3, 5), z(), z(), gr(4, 5)]);
    assert_witness_ok(&pyth, Some(q(-12, 25)));
}

#[test]
fn entanglement_witness_tampering_refused() {
    let rho = phi_plus();
    let cert = construct_entanglement_witness(&rho, 2, 2).unwrap();
    let w = cert.witness.unwrap().w;
    let mut bad = w.clone();
    bad[0][1] = g(1);
    bad[1][0] = z();
    assert_eq!(code(&verify_entanglement_witness(&rho, &bad, 2, 2, None)), RefusalCode::CertificateMismatch);
    let non_psd = diag(&[gr(-1, 2), gr(1, 2), gr(1, 2), gr(1, 2)]);
    assert_eq!(code(&verify_entanglement_witness(&non_psd, &w, 2, 2, None)), RefusalCode::CertificateMismatch);
    assert_eq!(code(&verify_entanglement_witness(&rho, &gmat_eye(4), 2, 2, None)), RefusalCode::CertificateMismatch);

    let singlet = psi_minus();
    let w = construct_entanglement_witness(&singlet, 2, 2).unwrap().witness.unwrap().w;
    let mut bad = w.clone();
    bad[0][3] = Gq::new(q(1, 1), q(1, 1));
    let r = verify_entanglement_witness(&singlet, &bad, 2, 2, None);
    assert!(r.unwrap_err().message.contains("Witness W must be Hermitian"));
    let negated: GMatrix = w.iter().map(|row| row.iter().map(|x| -x).collect()).collect();
    let r = verify_entanglement_witness(&singlet, &negated, 2, 2, None);
    assert!(r.unwrap_err().message.contains("is not strictly negative"));
    let mut bad = w.clone();
    bad[0][0] = g(-1);
    let r = verify_entanglement_witness(&singlet, &bad, 2, 2, None);
    assert!(r.unwrap_err().message.contains("negative on separable state"));
}

#[test]
fn separable_plus_plus_false_witness_refused() {
    let rho_sep: GMatrix = vec![vec![gr(1, 4); 4]; 4];
    let w_false = gmat_sub(&gmat_eye(4), &scale_dm(&rho_sep, q(2, 1))).unwrap();
    assert_eq!(code(&verify_entanglement_witness(&rho_sep, &w_false, 2, 2, None)), RefusalCode::CertificateMismatch);
    let fake = diag(&[gr(-1, 2), gr(1, 2), gr(1, 2), gr(1, 2)]);
    let e00 = diag(&[g(1), g(0), g(0), g(0)]);
    assert_eq!(code(&verify_entanglement_witness(&e00, &fake, 2, 2, None)), RefusalCode::CertificateMismatch);
    let non_herm = vec![vec![g(1), g(1)], vec![g(0), g(1)]];
    assert_eq!(code(&verify_entanglement_witness(&e00, &non_herm, 1, 2, None)), RefusalCode::InvalidInput);
    for rho in [phi_plus(), psi_minus()] {
        assert_witness_ok(&rho, Some(q(-1, 2)));
    }
}

#[test]
fn entanglement_witness_non_two_qubit_has_no_witness() {
    // New: outside 2x2 the search does not run; that is not a separability verdict.
    let cert = construct_entanglement_witness(&identity_dm(6), 2, 3).unwrap();
    assert!(cert.witness.is_none());
    assert_eq!(code(&construct_entanglement_witness(&identity_dm(4), 2, 3)), RefusalCode::InvalidInput);
}

// ---------------------------------------------------------------- capacity

#[test]
fn phase_pigeonhole_conflicts() {
    let phases = [g(1), gr(3, 5) + Gq::new(q(0, 1), q(4, 5)), Gq::new(q(3, 5), q(-4, 5))];
    let c = phase_pigeonhole_conflict(&phases, 2).unwrap();
    assert_eq!(c.conflict_indices, (0, 1));
    assert_eq!(c.conflict_distance_sq, q(4, 5));
    let c = phase_pigeonhole_conflict(&[g(1), g(-1), Gq::i()], 2).unwrap();
    assert_eq!((c.n_phases, c.bins), (3, 2));
    assert_eq!(c.conflict_indices, (0, 2));
    assert_eq!(c.bin_width, q(1, 2));
    assert_eq!(code(&phase_pigeonhole_conflict(&[g(1), g(-1)], 3)), RefusalCode::NotRetained);
    assert_eq!(code(&phase_pigeonhole_conflict(&[g(2), g(1)], 1)), RefusalCode::InvalidInput);
    assert_eq!(code(&phase_pigeonhole_conflict(&[g(1)], 0)), RefusalCode::InvalidInput);
}

#[test]
fn pseudo_angle_is_monotone_on_rational_unit_circle() {
    // New: phases in increasing true angle have increasing pseudo-angle.
    let pts = [
        g(1),
        Gq::new(q(4, 5), q(3, 5)),
        Gq::new(q(3, 5), q(4, 5)),
        Gq::i(),
        Gq::new(q(-3, 5), q(4, 5)),
        g(-1),
        Gq::new(q(-4, 5), q(-3, 5)),
        Gq::new(q(0, 1), q(-1, 1)),
        Gq::new(q(5, 13), q(-12, 13)),
        Gq::new(q(12, 13), q(-5, 13)),
    ];
    let t: Vec<Q> = pts.iter().map(pseudo_angle).collect();
    assert!(t.windows(2).all(|w| w[0] < w[1]));
    assert_eq!((t[0].clone(), t[3].clone(), t[5].clone(), t[7].clone()), (qi(0), qi(1), qi(2), qi(3)));
    assert!(t[9] < qi(4));
}

#[test]
fn holevo_dimension_bounds() {
    let rep = holevo_difference_bounds(&[(q(1, 2), ket0()), (q(1, 2), ket1())]).unwrap();
    assert_eq!((rep.chi_lower, rep.chi_upper, rep.ensemble_size, rep.dim), (qi(0), qi(1), 2, 2));
    assert_eq!(code(&holevo_difference_bounds(&[])), RefusalCode::InvalidInput);
    assert_eq!(code(&holevo_difference_bounds(&[(q(1, 3), ket0())])), RefusalCode::InvalidInput);
    // New refusals: negative weight, non-state, mixed dimensions.
    assert_eq!(code(&holevo_difference_bounds(&[(q(2, 1), ket0()), (q(-1, 1), ket1())])), RefusalCode::InvalidInput);
    assert_eq!(code(&holevo_difference_bounds(&[(q(1, 1), gmat_eye(2))])), RefusalCode::InvalidInput);
    assert_eq!(code(&holevo_difference_bounds(&[(q(1, 2), ket0()), (q(1, 2), identity_dm(3))])), RefusalCode::InvalidInput);
}

// ---------------------------------------------------------------- small checks

#[test]
fn small_checks_accept_and_refuse() {
    assert_eq!(verify_orthogonal_basis(&rot_state_basis()), Ok(true));
    assert_eq!(code(&verify_orthogonal_basis(&vec![vec![g(1), g(1)], vec![g(0), g(1)]])), RefusalCode::CertificateMismatch);
    assert_eq!(verify_frame_rigidity(&[gr(3, 5), gr(3, 5)]), Ok(true));
    assert_eq!(code(&verify_frame_rigidity(&[g(1), g(2)])), RefusalCode::CertificateMismatch);
    assert_eq!(code(&verify_frame_rigidity(&[])), RefusalCode::InvalidInput);
    assert_eq!(verify_sesquilinear_symmetry(&rot_state()), Ok(true));
    assert_eq!(code(&verify_sesquilinear_symmetry(&vec![vec![g(1), Gq::i()], vec![Gq::i(), g(1)]])), RefusalCode::CertificateMismatch);
    assert_eq!(verify_phase_boundary_telescoping(&[q(1, 2), q(-3, 1), q(7, 5)]), Ok(q(9, 10)));
    assert_eq!(code(&verify_phase_boundary_telescoping(&[q(1, 1)])), RefusalCode::InvalidInput);
    assert_eq!(verify_trotter_pair_normalization(&q(3, 1), &q(4, 1)), Ok(q(24, 1)));
    assert_eq!(code(&verify_trotter_pair_normalization(&q(-1, 1), &q(4, 1))), RefusalCode::InvalidInput);
}

fn rot_state_basis() -> GMatrix {
    vec![vec![gr(3, 5), gr(4, 5)], vec![gr(-4, 5), gr(3, 5)]]
}

#[test]
fn sorkin_i3_vanishes_for_born_readout() {
    let p = |x: i64| q(x, 1);
    assert_eq!(evaluate_sorkin_i3(&p(9), &p(4), &p(1), &p(0), &p(1), &p(1), &p(1)), p(7));
    for psi in [
        [g(1), g(2), g(-1)],
        [gr(3, 5), Gq::new(q(0, 1), q(4, 5)), Gq::new(q(1, 2), q(-1, 3))],
    ] {
        assert!(sorkin_i3_from_amplitudes(&psi).is_zero());
    }
}

#[test]
fn amplitude_bridge_readouts_and_obstruction() {
    let zs = [Gq::new(q(3, 5), q(4, 5)), g(2)];
    assert_eq!(quad_readout(&zs), q(5, 1));
    assert_eq!(quartic_readout(&zs), q(17, 1));
    assert_eq!(holonomy_gauge_invariant(&q(1, 2), &q(1, 3), &q(-5, 6)), q(0, 1));
    assert_eq!(verify_exponentiation_obstruction(&q(9, 2)), Ok(true));
    let obs = half_exponent_obstruction().unwrap();
    assert_eq!(obs.x_squared, q(4, 5));
    assert!(!obs.x_squared_is_rational_square);
    assert!(!obs.twenty_is_rational_square);
    assert!(!obs.u_has_square_root_in_q_i);
    assert_eq!(unit_square_root(&g(-1)), Ok(Some(Gq::i())));
    let w = Gq::new(q(3, 5), q(4, 5));
    let root = unit_square_root(&(&w * &w)).unwrap().unwrap();
    assert_eq!(&root * &root, &w * &w);
    assert_eq!(code(&unit_square_root(&g(2))), RefusalCode::InvalidInput);
}

#[test]
fn toric_code_logical_qubits_computed() {
    for l in 1..=6 {
        let c = compute_toric_syndrome_dimension(l).unwrap();
        assert!(c.stabilizers_commute);
        assert_eq!(c.n_qubits, 2 * l * l);
        assert_eq!(c.logical_qubits, 2, "L = {l}");
        if l >= 2 {
            assert_eq!((c.rank_x, c.rank_z), (l * l - 1, l * l - 1));
        }
    }
    assert_eq!(compute_toric_syndrome_dimension(32).unwrap().logical_qubits, 2);
    assert_eq!(code(&compute_toric_syndrome_dimension(0)), RefusalCode::InvalidInput);
    assert_eq!(code(&compute_toric_syndrome_dimension(33)), RefusalCode::BudgetExhausted);
}

// ---------------------------------------------------------------- Trotter

#[test]
fn trotter_m1_dimension_matches_built_matrix() {
    assert_eq!(code(&evaluate_trotter_m1_dimension(&bi(-1))), RefusalCode::InvalidInput);
    for m in [0i64, 1, 2, 5] {
        assert_eq!(evaluate_trotter_m1_dimension(&bi(m)).unwrap(), bi(8 * m));
    }
    for m in [1usize, 2] {
        let res = compute_exact_response_matrix(m, &q(1, 10)).unwrap();
        assert_eq!(BigInt::from(res.dim_g), evaluate_trotter_m1_dimension(&bi(m as i64)).unwrap());
        assert_eq!(res.matrix.len(), 8 * m);
    }
}

fn direct_response_m1(r: &Q) -> QMatrix {
    // Script-style evaluation for M = 1 (K = 2): explicit products, no cyclic shortcut.
    let (_, _, _, a, p) = fock_car_operators();
    let eye = mat_eye(16);
    let layer = |x: usize| -> QMatrix {
        eye.iter().zip(&p[x]).map(|(re, rp)| re.iter().zip(rp).map(|(e, v)| e + r * v).collect()).collect()
    };
    let t = [mat_mul(&layer(0), &layer(2)), mat_mul(&layer(1), &layer(3))];
    let scale = |m: &QMatrix, s: &Q| -> QMatrix { m.iter().map(|row| row.iter().map(|v| v * s).collect()).collect() };
    let nf = Q::one() / (Q::one() + r);
    let x0 = &nf * mat_trace(&mat_mul(&t[1], &t[0]));
    let half = q(1, 2);
    let quarter = q(1, 4);
    let mut dx = vec![Q::zero(); 8];
    let mut d2 = vec![vec![Q::zero(); 8]; 8];
    for j1 in 0..2 {
        for x1 in 0..4 {
            let mut prod = eye.clone();
            for k in (0..2).rev() {
                prod = mat_mul(&prod, &t[k]);
                if k == j1 {
                    prod = mat_mul(&prod, &scale(&a[x1], &half));
                }
            }
            dx[4 * j1 + x1] = &nf * mat_trace(&prod);
            for j2 in 0..2 {
                for x2 in 0..4 {
                    let mut prod = eye.clone();
                    for k in (0..2).rev() {
                        prod = mat_mul(&prod, &t[k]);
                        if k == j1 && k == j2 {
                            prod = mat_mul(&prod, &scale(&mat_mul(&a[x1], &a[x2]), &quarter));
                        } else if k == j1 {
                            prod = mat_mul(&prod, &scale(&a[x1], &half));
                        } else if k == j2 {
                            prod = mat_mul(&prod, &scale(&a[x2], &half));
                        }
                    }
                    d2[4 * j1 + x1][4 * j2 + x2] = &nf * mat_trace(&prod);
                }
            }
        }
    }
    (0..8)
        .map(|i| (0..8).map(|j| qi(4) * ((&d2[i][j] + &d2[j][i]) / qi(2) / &x0 - &dx[i] * &dx[j] / (&x0 * &x0))).collect())
        .collect()
}

#[test]
fn trotter_cyclic_evaluation_matches_direct_products() {
    for r in [q(1, 10), q(2, 3)] {
        let res = compute_exact_response_matrix(1, &r).unwrap();
        assert_eq!(res.matrix, direct_response_m1(&r));
    }
}

fn check_roots(m: usize, roots: &[(Q, usize)]) -> TrotterResponse {
    let res = compute_exact_response_matrix(m, &q(1, 10)).unwrap();
    let g = &res.matrix;
    assert!((0..g.len()).all(|i| (0..g.len()).all(|j| g[i][j] == g[j][i])));
    let mut total = 0;
    for (lam, mult) in roots {
        assert_eq!(matrix_nullity_shift(g, lam), *mult, "M={m} root {lam}");
        total += mult;
    }
    assert_eq!(total, 8 * m);
    res
}

#[test]
fn trotter_response_m1() {
    let res = check_roots(
        1,
        &[(q(0, 1), 3), (q(10, 21), 1), (q(21, 40), 1), (q(420, 841), 2), (q(-1, 706440), 1)],
    );
    assert_eq!((res.dim_g, res.zero_modes), (8, 3));
    assert_eq!(res.rayleigh_stag, q(-1, 706440));
    assert_eq!(res.inertia(), (4, 1, 3));
    let cp = characteristic_polynomial(&res.matrix);
    assert_eq!(cp.len(), 9);
    assert!(cp[0].is_one());
    assert!(cp[6..].iter().all(Zero::is_zero) && !cp[5].is_zero());
    for root in [q(0, 1), q(10, 21), q(21, 40), q(420, 841), q(-1, 706440)] {
        assert!(evaluate_polynomial(&cp, &root).is_zero());
    }
}

#[test]
fn trotter_response_m2() {
    let res = check_roots(
        2,
        &[
            (q(0, 1), 7),
            (Q::new(bi(753995740), bi(755374987)), 2),
            (Q::new(bi(459740), bi(755374987)), 2),
            (Q::new(bi(2155649600), bi(2266124961)), 1),
            (Q::new(bi(1378420), bi(2266124961)), 2),
            (Q::new(bi(31724818747), bi(30214999480)), 1),
            (Q::new(bi(-35281), bi(90644998440)), 1),
        ],
    );
    assert_eq!((res.dim_g, res.zero_modes), (16, 7));
    assert_eq!(res.rayleigh_stag, Q::new(bi(-35281), bi(90644998440)));
    assert_eq!(res.inertia(), (8, 1, 7));
    let cp = trotter_characteristic_polynomial(2, &q(1, 10)).unwrap();
    assert_eq!(cp.len(), 17);
    assert!(cp[10..].iter().all(Zero::is_zero) && !cp[9].is_zero());
    assert!(evaluate_polynomial(&cp, &Q::new(bi(-35281), bi(90644998440))).is_zero());
}

#[test]
fn trotter_response_m3() {
    let big = |s: &str| s.parse::<BigInt>().unwrap();
    let qq = |n: &str, d: &str| Q::new(big(n), big(d));
    let res = check_roots(
        3,
        &[
            (q(0, 1), 11),
            (qq("34237411405230", "22869873869701"), 2),
            (qq("18851893230", "22869873869701"), 2),
            (qq("12576823230", "22869873869701"), 4),
            (qq("6288467430", "22869873869701"), 2),
            (qq("1440996427589221", "914794954788040"), 1),
            (qq("1989754528644000", "1395062306051761"), 1),
            (qq("-12188547841", "55802492242070440"), 1),
        ],
    );
    assert_eq!((res.dim_g, res.zero_modes), (24, 11));
    // The script's closed_form_lambda_stag_m3 recorded this value at r = 1/10 only.
    assert_eq!(res.rayleigh_stag, qq("-12188547841", "55802492242070440"));
    assert_eq!(res.inertia(), (12, 1, 11));
}

#[test]
fn trotter_response_m4() {
    let res = compute_exact_response_matrix(4, &q(1, 10)).unwrap();
    assert_eq!((res.dim_g, res.zero_modes), (32, 15));
    let expected = Q::new("-14588472130734881".parse().unwrap(), "95169874374532062745640".parse().unwrap());
    assert_eq!(res.rayleigh_stag, expected);
    assert_eq!(res.inertia().1, 1);
    assert!(matrix_nullity_shift(&res.matrix, &expected) == 1);
}

#[test]
fn trotter_closed_forms_match_computation() {
    assert_eq!(closed_form_lambda_stag_m1(&q(1, 10)), Ok(q(-1, 706440)));
    assert_eq!(closed_form_lambda_stag_m2(&q(1, 10)), Ok(Q::new(bi(-35281), bi(90644998440))));
    for r in [q(1, 3), q(2, 1), q(-1, 7)] {
        let m1 = compute_exact_response_matrix(1, &r).unwrap().rayleigh_stag;
        assert_eq!(closed_form_lambda_stag_m1(&r).unwrap(), m1, "M=1, r={r}");
    }
    for r in [q(1, 3), q(2, 1)] {
        let m2 = compute_exact_response_matrix(2, &r).unwrap().rayleigh_stag;
        assert_eq!(closed_form_lambda_stag_m2(&r).unwrap(), m2, "M=2, r={r}");
    }
    let m3 = compute_exact_response_matrix(3, &q(1, 10)).unwrap().rayleigh_stag;
    let (m1, m2) = (closed_form_lambda_stag_m1(&q(1, 10)).unwrap(), closed_form_lambda_stag_m2(&q(1, 10)).unwrap());
    assert!(m1.is_negative() && m2.is_negative() && m3.is_negative());
    assert!(m1.abs() > m2.abs() && m2.abs() > m3.abs());
}

#[test]
fn trotter_layer_trace_laws() {
    let (_, _, _, _, p) = fock_car_operators();
    let eye = mat_eye(16);
    let s = q(1, 10);
    let layer = |x: usize| -> QMatrix {
        eye.iter().zip(&p[x]).map(|(re, rp)| re.iter().zip(rp).map(|(e, v)| e + &s * v).collect()).collect()
    };
    let l: Vec<QMatrix> = (0..4).map(layer).collect();
    let t0 = mat_mul(&l[0], &l[2]);
    let t1 = mat_mul(&l[1], &l[3]);
    assert_eq!(mat_trace(&mat_mul(&t0, &t1)), mat_trace(&mat_mul(&t1, &t0)));
    let fwd = mat_mul(&t0, &t1);
    let fwd_t: QMatrix = (0..16).map(|i| (0..16).map(|j| fwd[j][i].clone()).collect()).collect();
    assert_eq!(fwd_t, mat_mul(&t1, &t0));
    let seq = mat_mul(&mat_mul(&l[0], &l[1]), &mat_mul(&l[2], &l[3]));
    assert_ne!(mat_trace(&fwd), mat_trace(&seq));
}

#[test]
fn trotter_invalid_parameters_refused() {
    assert_eq!(code(&compute_exact_response_matrix(0, &q(1, 10))), RefusalCode::InvalidInput);
    assert_eq!(code(&compute_exact_response_matrix(1, &q(-1, 1))), RefusalCode::InvalidInput);
    assert_eq!(code(&compute_exact_response_matrix(9, &q(1, 10))), RefusalCode::BudgetExhausted);
    assert_eq!(code(&closed_form_lambda_stag_m1(&q(-2, 1))), RefusalCode::InvalidInput);
    assert_eq!(symmetric_inertia(&[vec![q(0, 1), q(1, 1)], vec![q(1, 1), q(0, 1)]]), Some((1, 1, 0)));
    assert_eq!(symmetric_inertia(&[vec![q(0, 1), q(1, 1)], vec![q(2, 1), q(0, 1)]]), None);
}

#[test]
fn trotter_lean_receipt_lists_checked_theorems() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf();
    let receipt = std::fs::read_to_string(root.join("dag/derivations/06_wdp/evidence/lean_receipts/wdp_trotter_char_poly_verification.json")).unwrap();
    assert!(receipt.contains("\"verified\": true"));
    for thm in ["m1_dim_eq_8m", "m1_zero_mode_law", "m2_zero_mode_law", "m3_zero_mode_law", "m1_closed_form_exact", "m2_decays_to_m3"] {
        assert!(receipt.contains(&format!("\"{thm}\": []")), "{thm}");
    }
}
