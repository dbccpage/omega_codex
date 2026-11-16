//! DER-9163: direct matrix baselines, source fixtures, and certificate mutations.
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use omega_codex_kernels::reconstruction_certificate::{check, Certificate, Matrix, Rejection};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
fn table(lags: &[Q]) -> Matrix {
    (0..lags.len())
        .map(|i| {
            (0..lags.len())
                .map(|j| lags[i.abs_diff(j)].clone())
                .collect()
        })
        .collect()
}
fn cert(p: &[Q]) -> Certificate {
    Certificate {
        dimension: p.len(),
        coefficients: p.to_vec(),
    }
}

// Independent Leibniz determinant, intentionally not elimination or inverse construction.
fn determinant(a: &Matrix) -> Q {
    if a.is_empty() {
        return Q::one();
    }
    let mut value = Q::zero();
    for j in 0..a.len() {
        let minor: Matrix = a[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .map(|(_, v)| v.clone())
                    .collect()
            })
            .collect();
        let term = &a[0][j] * determinant(&minor);
        if j % 2 == 0 {
            value += term;
        } else {
            value -= term;
        }
    }
    value
}

#[test]
fn all_seven_supplied_fixtures_and_recurrence_predictions() {
    let fixtures = vec![
        (
            vec![q(2, 1), q(1, 1), q(-1, 1)],
            vec![q(-1, 1), q(1, 1)],
            q(-2, 1),
        ),
        (
            vec![q(1, 1), q(3, 5), q(-7, 25)],
            vec![q(-1, 1), q(6, 5)],
            q(-117, 125),
        ),
        (
            vec![q(1, 1), q(0, 1), q(0, 1), q(1, 1)],
            vec![q(1, 1), q(0, 1), q(0, 1)],
            q(0, 1),
        ),
        (vec![q(1, 1), q(1, 1)], vec![q(1, 1)], q(1, 1)),
        (
            vec![q(1, 1), q(2, 1), q(1, 1)],
            vec![q(1, 1), q(0, 1)],
            q(2, 1),
        ),
        (
            vec![q(1, 1), q(5, 4), q(17, 8)],
            vec![q(-1, 1), q(5, 2)],
            q(65, 16),
        ),
        (
            vec![q(0, 1), q(1, 1), q(0, 1)],
            vec![q(1, 1), q(0, 1)],
            q(1, 1),
        ),
    ];
    for (lags, p, expected) in &fixtures {
        let result = check(&table(lags), &cert(p)).unwrap();
        assert_eq!(&result.predicted_next, expected);
        let recurrence: Q = (0..p.len())
            .map(|i| &p[i] * &lags[lags.len() - p.len() + i])
            .sum();
        assert_eq!(result.predicted_next, recurrence);
        assert!(!determinant(&result.metric).is_zero());
    }
    println!("7 source fixtures; all exact predictions and independent determinants passed");
}

#[test]
fn malformed_shapes_and_certificate_lengths_are_rejected_without_panics() {
    let c = cert(&[q(1, 1)]);
    for g in [vec![], vec![vec![]], vec![vec![q(1, 1)]]] {
        assert!(matches!(check(&g, &c), Err(Rejection::TooFewReceipts)));
    }
    for g in [
        vec![vec![q(1, 1)], vec![q(1, 1), q(1, 1)]],
        vec![vec![q(1, 1); 3]; 2],
    ] {
        assert!(matches!(check(&g, &c), Err(Rejection::ReceiptShape)));
    }
    let g = table(&[q(1, 1), q(1, 1)]);
    for r in [0, 2, usize::MAX] {
        assert!(matches!(
            check(
                &g,
                &Certificate {
                    dimension: r,
                    coefficients: vec![]
                }
            ),
            Err(Rejection::Dimension)
        ));
    }
    for p in [vec![], vec![q(1, 1), q(99, 1)]] {
        assert!(matches!(
            check(
                &g,
                &Certificate {
                    dimension: 1,
                    coefficients: p
                }
            ),
            Err(Rejection::CoefficientLength)
        ));
    }
}

#[test]
fn nonsymmetric_negative_control_is_rejected_independently() {
    let g = vec![
        vec![q(1, 1), q(1, 1), q(-1, 1)],
        vec![q(-1, 1), q(1, 1), q(1, 1)],
        vec![q(-1, 1), q(-1, 1), q(1, 1)],
    ];
    assert!(matches!(
        check(&g, &cert(&[q(-1, 1), q(0, 1)])),
        Err(Rejection::NotSymmetric { .. })
    ));
}

#[test]
fn singular_metric_bad_transport_and_unreproduced_cells_are_rejected() {
    assert!(matches!(
        check(
            &table(&[q(0, 1), q(0, 1), q(0, 1)]),
            &cert(&[q(1, 1), q(0, 1)])
        ),
        Err(Rejection::SingularMetric)
    ));
    let g = table(&[q(2, 1), q(1, 1), q(-1, 1)]);
    assert!(matches!(
        check(&g, &cert(&[q(1, 1), q(1, 1)])),
        Err(Rejection::NotIsometric)
    ));
    let mut corrupt = g.clone();
    corrupt[0][2] = q(0, 1);
    corrupt[2][0] = q(0, 1);
    assert!(matches!(
        check(&corrupt, &cert(&[q(-1, 1), q(1, 1)])),
        Err(Rejection::ReceiptMismatch { .. })
    ));
}

#[test]
fn every_fixture_cell_and_coefficient_mutation_is_rejected() {
    let g = table(&[q(2, 1), q(1, 1), q(-1, 1)]);
    let c = cert(&[q(-1, 1), q(1, 1)]);
    let mut rejected = 0;
    for i in 0..3 {
        for j in 0..3 {
            for delta in [-1, 1] {
                let mut changed = g.clone();
                changed[i][j] += q(delta, 1);
                assert!(check(&changed, &c).is_err());
                rejected += 1;
            }
        }
    }
    for i in 0..2 {
        for delta in [-1, 1] {
            let mut changed = c.clone();
            changed.coefficients[i] += q(delta, 1);
            assert!(check(&g, &changed).is_err());
            rejected += 1;
        }
    }
    assert_eq!(rejected, 22);
    println!("22 cell/coefficient mutations rejected");
}

#[test]
fn arbitrary_precision_exceeds_i128_without_overflow() {
    let huge = Q::from_integer(BigInt::one() << 300usize);
    let g = table(&[huge.clone(), huge.clone()]);
    let result = check(&g, &cert(&[Q::one()])).unwrap();
    assert_eq!(result.predicted_next, huge);
}

#[test]
fn raw_invalid_or_noncanonical_rationals_are_rejected() {
    let valid = table(&[q(1, 1), q(1, 1)]);
    for bad in [
        Q::new_raw(1.into(), 0.into()),
        Q::new_raw(2.into(), 2.into()),
        Q::new_raw((-1).into(), (-1).into()),
    ] {
        let mut g = valid.clone();
        g[0][0] = bad.clone();
        assert!(matches!(
            check(&g, &cert(&[Q::one()])),
            Err(Rejection::InvalidRational)
        ));
        assert!(matches!(
            check(&valid, &cert(&[bad])),
            Err(Rejection::InvalidRational)
        ));
    }
}

#[test]
fn bounded_two_dimensional_certificates_match_direct_equations() {
    // Every symmetric Toeplitz 3x3 table with a,b,d in -2..2, and every
    // candidate companion last column (u,v) in -2..2: 3,125 comparisons.
    // Baseline has no inverse, matrix products, or orbit-building helper.
    let mut comparisons = 0;
    let mut accepted = 0;
    for a in -2..=2 {
        for b in -2..=2 {
            for d in -2..=2 {
                for u in -2..=2 {
                    for v in -2..=2 {
                        let direct = a * a - b * b != 0
                            && b * u + a * v == b
                            && a * u * u + 2 * b * u * v + a * v * v == a
                            && a * u + b * v == d;
                        let result = check(
                            &table(&[q(a, 1), q(b, 1), q(d, 1)]),
                            &cert(&[q(u, 1), q(v, 1)]),
                        );
                        assert_eq!(result.is_ok(), direct, "a={a} b={b} d={d} u={u} v={v}");
                        if let Ok(model) = result {
                            let next = b * u + d * v;
                            assert_eq!(model.predicted_next, q(next, 1));
                            accepted += 1;
                        }
                        comparisons += 1;
                    }
                }
            }
        }
    }
    assert_eq!(comparisons, 3125);
    assert!(accepted > 0);
    println!("{comparisons} direct equation comparisons; {accepted} accepted certificates");
}

#[test]
fn accepted_model_does_not_authorize_observed_continuation() {
    let g = table(&[q(2, 1), q(1, 1), q(-1, 1)]);
    let result = check(&g, &cert(&[q(-1, 1), q(1, 1)])).unwrap();
    assert_eq!(result.predicted_next, q(-2, 1));
    // A nonlinear three-cycle of these equally sized vectors gives v3=v0.
    // Its old Gram block is unchanged; the next readout is G00=2.
    assert_eq!(g[0][0], q(2, 1));
    assert_ne!(g[1][0], g[0][2]); // G13 disagrees with old G02.
    assert_ne!(g[2][0], g[1][2]); // G23 disagrees with old G12.
}
