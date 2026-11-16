use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use omega_codex_kernels::comparison_propagation::*;
use omega_codex_kernels::po::core_types::RationalMatrix as Matrix;

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn v(a: &[i64]) -> Vec<Q> {
    a.iter().map(|&n| q(n)).collect()
}
fn input(rows: &[&[i64]], s: &[usize]) -> Input {
    Input {
        kernel: rows
            .iter()
            .map(|r| r.iter().map(|&n| n.into()).collect())
            .collect(),
        operation: s.iter().map(|&i| Some(i)).collect(),
        scope: Scope::FiniteClosedCarrier,
        nullspace_certificate: None,
    }
}
fn validate_receipt(i: &Input) -> Receipt {
    let r = check(i);
    assert_eq!(r.validity, Validity::Valid);
    assert_eq!(r.symmetric, Some(true));
    assert_eq!(r.psd, Some(true));
    assert_eq!(r.scope, Scope::FiniteClosedCarrier);
    let k = Matrix::from_rows(
        i.kernel
            .iter()
            .map(|row| {
                row.iter()
                    .map(|x| Q::new(x.numerator.clone(), x.denominator.clone()))
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    assert!(verify_factor(&k, r.psd_factor.as_ref().unwrap()));
    assert_eq!(r.nullspace_basis.len(), r.carrier_size - r.rank.unwrap());
    if let Some(w) = &r.witness {
        assert!(verify_failure(
            &k,
            &i.operation.iter().map(|s| s.unwrap()).collect::<Vec<_>>(),
            w
        ));
    }
    r
}

#[test]
fn a_invariance_is_needed_for_the_sufficient_theorem() {
    let i = input(&[&[1, 0], &[0, 0]], &[1, 0]);
    let r = validate_receipt(&i);
    assert_eq!(
        (r.comparison_invariant, r.propagation),
        (Some(false), Some(false))
    );
    let w = r.witness.unwrap();
    assert_eq!(w.coefficients, v(&[0, 1]));
    assert_eq!((w.reference, w.transformed_pairing), (0, q(1)));
}

#[test]
fn b_normalization_and_permutation_do_not_suffice() {
    let rows: &[&[i64]] = &[&[1, 0, -1], &[0, 1, 0], &[-1, 0, 1]];
    let r = validate_receipt(&input(rows, &[1, 2, 0]));
    let k = Matrix::from_i64(rows);
    let a = v(&[1, 0, 1]);
    let ja = push(&[1, 2, 0], &a).unwrap();
    assert_eq!(ja, v(&[1, 1, 0]));
    assert_eq!(quadratic(&k, &a).unwrap(), q(0));
    assert_eq!(quadratic(&k, &ja).unwrap(), q(2));
    assert_eq!(k.matvec(&ja).unwrap()[0], q(1));
    assert_eq!(r.propagation, Some(false));
    assert_eq!(r.comparison_invariant, Some(false));
}

#[test]
fn c_symmetric_invariant_but_indefinite() {
    let rows: &[&[i64]] = &[&[0, 1], &[1, 0]];
    let r = check(&input(rows, &[0, 1]));
    assert_eq!(r.symmetric, Some(true));
    assert_eq!(r.psd, Some(false));
    assert_eq!(r.comparison_invariant, Some(true));
    assert_eq!(r.propagation, None);
    assert!(matches!(r.validity, Validity::Invalid(_)));
    let k = Matrix::from_i64(rows);
    assert_eq!(quadratic(&k, &v(&[1, 0])).unwrap(), q(0));
    assert_eq!(k.matvec(&v(&[1, 0])).unwrap()[1], q(1));
    assert_eq!(quadratic(&k, &v(&[1, -1])).unwrap(), q(-2));
}

#[test]
fn d_nonsymmetric_is_rejected_not_called_psd() {
    let rows: &[&[i64]] = &[&[0, 1], &[-1, 0]];
    let r = check(&input(rows, &[0, 1]));
    assert_eq!(r.symmetric, Some(false));
    assert_eq!(r.psd, None);
    assert_eq!(r.propagation, None);
    assert!(matches!(r.validity, Validity::Invalid(_)));
    let k = Matrix::from_i64(rows);
    assert_eq!(quadratic(&k, &v(&[1, 0])).unwrap(), q(0));
    assert_eq!(k.data[0][1], q(1));
}

#[test]
fn e_descent_without_invariance_or_injectivity() {
    let r = validate_receipt(&input(&[&[1, 0, 0], &[0, 1, 0], &[0, 0, 0]], &[0, 0, 2]));
    assert_eq!(r.rank, Some(2));
    assert_eq!(r.propagation, Some(true));
    assert_eq!(r.comparison_invariant, Some(false));
    assert_eq!(r.induced_injective, Some(false));
    assert_eq!(r.induced_bijective, Some(false));
}

#[test]
fn f_closed_positive_rotation_and_complete_basis() {
    let mut i = input(
        &[
            &[1, 0, -1, 0],
            &[0, 1, 0, -1],
            &[-1, 0, 1, 0],
            &[0, -1, 0, 1],
        ],
        &[1, 2, 3, 0],
    );
    let basis = vec![v(&[1, 0, 1, 0]), v(&[0, 1, 0, 1])];
    let r = validate_receipt(&i);
    assert_eq!(r.rank, Some(2));
    assert_eq!(r.nullspace_basis, basis);
    assert_eq!(
        (r.propagation, r.comparison_invariant, r.induced_bijective),
        (Some(true), Some(true), Some(true))
    );
    i.nullspace_certificate = Some(vec![vec![1.into(), 0.into(), 1.into(), 0.into()]]);
    assert!(matches!(check(&i).validity, Validity::Invalid(_)));
    i.nullspace_certificate
        .as_mut()
        .unwrap()
        .push(vec![0.into(), 1.into(), 0.into(), 1.into()]);
    validate_receipt(&i);
    i.nullspace_certificate.as_mut().unwrap()[1] =
        i.nullspace_certificate.as_ref().unwrap()[0].clone();
    assert!(matches!(check(&i).validity, Validity::Invalid(_)));
}

#[test]
fn recurrence_is_a_model_receipt_and_prefix_is_out_of_scope() {
    let coords: [(i64, i64); 4] = [(125, 0), (75, 100), (-35, 120), (-117, 44)];
    let kernel: Vec<Vec<Fraction>> = coords
        .iter()
        .map(|(x, y)| {
            coords
                .iter()
                .map(|(u, v)| Fraction {
                    numerator: (x * u + y * v).into(),
                    denominator: 15625.into(),
                })
                .collect()
        })
        .collect();
    let i = Input {
        kernel: kernel.clone(),
        operation: vec![Some(1), Some(2), Some(3), None],
        scope: Scope::ObservationPrefix,
        nullspace_certificate: None,
    };
    let r = check(&i);
    assert!(matches!(r.validity, Validity::OutOfScope(_)));
    assert_eq!(r.propagation, None);
    assert_eq!(r.comparison_invariant, None);
    assert_eq!(r.psd, Some(true));
    let c = Q::new(3.into(), 5.into());
    let d = q(2) * &c * &c - q(1);
    let prediction = q(4) * &c * &c * &c - q(3) * &c;
    assert_eq!(d, Q::new((-7).into(), 25.into()));
    assert_eq!(prediction, Q::new((-117).into(), 125.into()));
    assert_eq!(
        Q::new(
            kernel[0][3].numerator.clone(),
            kernel[0][3].denominator.clone()
        ),
        prediction
    );
    for a in [&[5, -6, 5, 0][..], &[0, 5, -6, 5][..]] {
        assert!(
            verify_relation(&kernel, &v(a).into_iter().enumerate().collect::<Vec<_>>()).unwrap()
        );
    }
    // A changed receipt is checked rather than overwritten with the prediction.
    let mut wrong = kernel;
    wrong[0][3] = 0.into();
    wrong[3][0] = 0.into();
    assert!(verify_relation(&wrong, &[(0, q(5)), (1, q(-6)), (2, q(5))]).is_err());
}

#[test]
fn repeated_labels_and_noninjective_push_accumulate() {
    assert_eq!(
        consolidate(3, &[(0, q(2)), (1, q(-3)), (0, q(-2)), (2, q(5))]).unwrap(),
        v(&[0, -3, 5])
    );
    assert_eq!(push(&[0, 0, 0], &v(&[2, -3, 5])).unwrap(), v(&[4, 0, 0]));
    assert!(consolidate(2, &[(2, q(1))]).is_err());
    let r = validate_receipt(&input(&[&[1, 1], &[1, 1]], &[0, 0]));
    assert_eq!(r.rank, Some(1));
    assert_eq!(r.induced_bijective, Some(true));
    assert_eq!(r.comparison_invariant, Some(true));
}

#[test]
fn zero_and_empty_carriers_are_degenerate_valid_cases() {
    for i in [input(&[&[0, 0], &[0, 0]], &[0, 0]), input(&[], &[])] {
        let r = validate_receipt(&i);
        assert_eq!(r.rank, Some(0));
        assert_eq!(r.psd_factor, Some(vec![]));
        assert_eq!(r.propagation, Some(true));
        assert_eq!(r.induced_bijective, Some(true));
    }
}

#[test]
fn invalid_fractions_shapes_and_incomplete_operations() {
    let good = input(&[&[1, 0], &[0, 0]], &[0, 1]);
    let mut i = good.clone();
    i.kernel[0][0].denominator = BigInt::zero();
    assert!(matches!(check(&i).validity, Validity::Invalid(_)));
    let mut i = good.clone();
    i.kernel[0].pop();
    assert!(matches!(check(&i).validity, Validity::Invalid(_)));
    for s in [vec![Some(0)], vec![Some(0), None], vec![Some(0), Some(2)]] {
        let mut i = good.clone();
        i.operation = s;
        let r = check(&i);
        assert!(matches!(r.validity, Validity::OutOfScope(_)));
        assert_eq!(r.propagation, None);
    }
    let mut i = good;
    i.kernel[0][0] = Fraction {
        numerator: (-1).into(),
        denominator: (-1).into(),
    };
    validate_receipt(&i);
}

#[test]
fn factor_and_failure_receipts_reject_mutations() {
    let k = Matrix::from_i64(&[&[2, 1], &[1, 2]]);
    let mut f = psd_factor(&k).unwrap();
    assert!(verify_factor(&k, &f));
    f[0].0 += Q::one();
    assert!(!verify_factor(&k, &f));
    assert!(psd_factor(&Matrix::from_i64(&[&[1, 1], &[1, 0]])).is_none());
    assert!(psd_factor(&Matrix::from_i64(&[&[-1]])).is_none());
    let k = Matrix::from_i64(&[&[1, 0], &[0, 0]]);
    let mut w = check(&input(&[&[1, 0], &[0, 0]], &[1, 0])).witness.unwrap();
    assert!(verify_failure(&k, &[1, 0], &w));
    w.transformed_pairing += Q::one();
    assert!(!verify_failure(&k, &[1, 0], &w));
}
