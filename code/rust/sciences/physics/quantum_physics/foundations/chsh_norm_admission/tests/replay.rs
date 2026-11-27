//! Exact regression and adversarial controls for the norm/dual CHSH witnesses.
//! Port of the removed Python test corpus test_chsh_norm_admission.py, plus a check that the
//! replay equals the `finite_replay` block of dag/derivations/evidence/chsh_norm_admission/verification.json.
//! AuthorityEffect: None.

use tfqm_chsh_norm_admission::*;

fn s(n: i64, d: i64) -> Qsqrt2 {
    Qsqrt2::rational(q(n, d))
}

fn err<T: std::fmt::Debug>(r: Result<T, AdmissionError>, fragment: &str) {
    match r {
        Err(e) => assert!(e.0.contains(fragment), "error {:?} lacks {fragment:?}", e.0),
        Ok(v) => panic!("expected refusal containing {fragment:?}, got {v:?}"),
    }
}

#[test]
fn exact_quadratic_field_arithmetic_and_order() {
    let r = Qsqrt2::root_two();
    let one = Qsqrt2::one();
    assert_eq!(&r * &r, Qsqrt2::int(2));
    assert!(one < r && r < s(3, 2));
    assert!(s(7, 5) < r && r < s(10, 7));
    assert_eq!(r.div(&r).unwrap(), one);
    assert_eq!(one.div(&r).unwrap(), r.div(&Qsqrt2::int(2)).unwrap());
    assert_eq!(&(&one + &r) * &(&r - &one), one);
    assert!(-s(3, 2) < -r.clone() && -r.clone() < -one.clone());
    assert_eq!((&one - &r).abs(), &r - &one);
    err(r.div(&Qsqrt2::zero()), "division by zero");
}

#[test]
fn sign_covers_every_quadrant() {
    let r = Qsqrt2::root_two();
    assert_eq!(Qsqrt2::zero().sign(), 0);
    assert_eq!(Qsqrt2::new(q(3, 1), q(-2, 1)).sign(), 1); // 3 - 2.83
    assert_eq!(Qsqrt2::new(q(-3, 1), q(2, 1)).sign(), -1);
    assert_eq!(Qsqrt2::new(q(1, 1), q(-1, 1)).sign(), -1); // 1 - 1.41
    assert_eq!(Qsqrt2::new(q(-1, 1), q(1, 1)).sign(), 1);
    assert_eq!((-r.clone()).sign(), -1);
    assert_eq!(Qsqrt2::new(q(-1, 1), q(-1, 1)).sign(), -1);
    assert_eq!(s(-1, 2).sign(), -1);
}

fn witness(norm: Norm) -> ([Vector; 2], [Vector; 2]) {
    let (_, st, ef) = fixtures().into_iter().find(|(n, _, _)| *n == norm).unwrap();
    (st, ef)
}

#[test]
fn norm_dual_witnesses_and_probability_tables() {
    let r = Qsqrt2::root_two();
    for (norm, expected, square) in
        [(Norm::L1, Qsqrt2::int(4), 16), (Norm::Linfty, Qsqrt2::int(4), 16), (Norm::L2, &Qsqrt2::int(2) * &r, 8)]
    {
        let (states, effects) = witness(norm);
        let c = norm_dual_correlations(norm, &states, &effects).unwrap();
        assert_eq!(chsh(&c), expected);
        assert_eq!(&chsh(&c) * &chsh(&c), Qsqrt2::int(square));
        let behavior = behavior_from_correlations(&c).unwrap();
        assert_eq!(behavior_correlations(&behavior).unwrap(), c);
        for row in &behavior {
            assert_eq!(row.iter().fold(Qsqrt2::zero(), |a, v| &a + v), Qsqrt2::one());
            assert_eq!(&row[0] + &row[1], s(1, 2));
            assert_eq!(&row[0] + &row[2], s(1, 2));
        }
        if norm != Norm::L2 {
            let pr = [s(1, 2), s(0, 1), s(0, 1), s(1, 2)];
            assert_eq!(behavior[..3], [pr.clone(), pr.clone(), pr]);
            assert_eq!(behavior[3], [s(0, 1), s(1, 2), s(1, 2), s(0, 1)]);
        }
    }
}

#[test]
fn l2_does_not_admit_the_l1_dual_effects() {
    let basis = [vector(1, 0), vector(0, 1)];
    let l1_effects = [vector(1, 1), vector(1, -1)];
    err(norm_dual_correlations(Norm::L2, &basis, &l1_effects), "outside the l2");
    // Testing effects against the primal infinity ball would incorrectly pass.
    err(norm_dual_correlations(Norm::Linfty, &basis, &l1_effects), "outside the l1");
    err(norm_dual_correlations(Norm::L1, &[vector(1, 1), vector(0, 1)], &basis), "outside the l1");
}

#[test]
fn parallelogram_is_a_real_admission_not_a_norm_label() {
    let (e1, e2) = (vector(1, 0), vector(0, 1));
    assert_eq!(parallelogram_defect(&e1, &e2, Norm::L1), Qsqrt2::int(4));
    assert_eq!(parallelogram_defect(&e1, &e2, Norm::Linfty), Qsqrt2::int(-2));
    require_parallelogram(&e1, &e2, Norm::L2).unwrap();
    for norm in [Norm::L1, Norm::Linfty] {
        err(require_parallelogram(&e1, &e2, norm), "parallelogram");
    }
    // A non-basis pair also checks actual squared-norm arithmetic.
    require_parallelogram(&[s(3, 5), s(4, 5)], &[Qsqrt2::root_two(), Qsqrt2::int(-1)], Norm::L2).unwrap();
}

#[test]
fn all_local_vertices_and_positive_mixtures_obey_two() {
    let assignments = local_assignments();
    assert_eq!(assignments.len(), 16);
    assert_eq!(assignments[0], [-1, -1, -1, -1]);
    assert_eq!(assignments[1], [-1, -1, -1, 1]);
    let mut values = Vec::new();
    for (i, a) in assignments.iter().enumerate() {
        let c = deterministic_correlations(a).unwrap();
        let value = chsh(&c);
        assert_eq!(value.abs(), Qsqrt2::int(2));
        values.push(value);
        let vertex: Vec<Q> = (0..16).map(|j| q(i64::from(i == j), 1)).collect();
        assert_eq!(behavior_correlations(&local_mixture(&vertex).unwrap()).unwrap(), c);
    }
    assert_eq!(values.iter().filter(|v| **v == Qsqrt2::int(2)).count(), 8);
    assert_eq!(values.iter().filter(|v| **v == Qsqrt2::int(-2)).count(), 8);
    for weights in [vec![q(1, 16); 16], (1..=16).map(|i| q(i, 136)).collect::<Vec<_>>()] {
        let actual = chsh(&behavior_correlations(&local_mixture(&weights).unwrap()).unwrap());
        let expected = weights.iter().zip(&values).fold(Qsqrt2::zero(), |a, (w, v)| &a + &(&Qsqrt2::rational(w.clone()) * v));
        assert_eq!(actual, expected);
        assert!(actual.abs() <= Qsqrt2::int(2));
    }
    err(deterministic_correlations(&[1, 1, 0, 1]), "integer signs");
}

#[test]
fn signed_global_pr_witness_is_refused_by_positive_joint_interface() {
    // The signed extension w = (1 + CHSH(lambda))/16 reproduces PR correlations, but its eight
    // negative entries violate exactly the admission under test.
    let assignments = local_assignments();
    let chsh_of = |a: &[i64; 4]| chsh(&deterministic_correlations(a).unwrap());
    let weights: Vec<Q> = assignments.iter().map(|a| (q(1, 1) + chsh_of(a).a) / q(16, 1)).collect();
    assert_eq!(weights.iter().fold(q(0, 1), |a, w| a + w), q(1, 1));
    assert_eq!(weights.iter().filter(|w| **w == q(-1, 16)).count(), 8);
    let total = weights.iter().zip(&assignments).fold(Qsqrt2::zero(), |acc, (w, a)| &acc + &(&Qsqrt2::rational(w.clone()) * &chsh_of(a)));
    assert_eq!(total, Qsqrt2::int(4));
    err(local_mixture(&weights), "nonnegative");
    err(local_mixture(&vec![q(1, 8); 16]), "16 nonnegative normalized");
    err(local_mixture(&vec![q(1, 15); 15]), "16 nonnegative");
}

#[test]
fn invalid_probabilities_normalization_and_signalling_are_refused() {
    let z = Qsqrt2::zero();
    for correlation in [s(3, 2), -Qsqrt2::root_two()] {
        err(behavior_from_correlations(&[correlation, z.clone(), z.clone(), z.clone()]), "correlations");
    }
    let uniform: Behavior = std::array::from_fn(|_| std::array::from_fn(|_| s(1, 4)));
    let mut negative = uniform.clone();
    negative[0] = [s(-1, 4), s(3, 4), s(1, 4), s(1, 4)];
    err(validate_behavior(&negative), "probabilities");
    let mut above = uniform.clone();
    above[0] = [s(5, 4), s(0, 1), s(0, 1), s(0, 1)];
    err(validate_behavior(&above), "probabilities");
    let mut unnormalized = uniform.clone();
    unnormalized[0][0] = s(1, 2);
    err(validate_behavior(&unnormalized), "normalized");
    let mut signalling = uniform.clone();
    signalling[0] = [s(1, 2), s(1, 2), s(0, 1), s(0, 1)];
    err(validate_behavior(&signalling), "Alice marginal");
    signalling[0] = [s(1, 2), s(0, 1), s(1, 2), s(0, 1)];
    err(validate_behavior(&signalling), "Bob marginal");
    validate_behavior(&uniform).unwrap();
}

#[test]
fn replay_is_exact_and_scoped() {
    let receipt = replay().unwrap();
    assert_eq!(receipt["schema"], "chsh-norm-admission/1");
    assert_eq!(receipt["witnesses"]["l2"]["chsh"], serde_json::json!({"rational": "0", "sqrt2_coefficient": "2"}));
    assert_eq!(receipt["witnesses"]["l1"]["chsh"], serde_json::json!({"rational": "4", "sqrt2_coefficient": "0"}));
    assert_eq!(receipt["witnesses"]["linfty"]["basis_parallelogram_defect"]["rational"], "-2");
    assert_eq!(receipt["positive_mixture_weights"][0], "1/136");
    assert_eq!(receipt["positive_mixture_weights"][15], "2/17");
    assert!(receipt["scope"].as_str().unwrap().contains("no physical reconstruction"));
}

#[test]
fn replay_matches_the_recorded_receipt() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../../../../dag/derivations/evidence/chsh_norm_admission/verification.json");
    let receipt: serde_json::Value = serde_json::from_slice(&std::fs::read(path).expect("receipt is readable")).unwrap();
    assert_eq!(replay().unwrap(), receipt["finite_replay"]);
}
