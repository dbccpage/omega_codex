use inquiry_boundary::deficiency_lp::{Certificate, CertificateError, DeficiencyLp, ProblemError};
use inquiry_boundary::BigInt;

#[test]
fn exact_binary_erasure_certificate_with_distinct_denominators() {
    let source = vec![vec![5.into()], vec![5.into()]];
    let target = vec![vec![5.into(), 0.into()], vec![0.into(), 5.into()]];
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let primal = [1, 1, 5, 5, 10, 0, 5, 0, 10, 0, 5, 0, 10, 5, 10, 0, 0].map(BigInt::from);
    let dual = [0, 0, -1, -1, 0, -1, -1, 0, 0, -1, -1].map(BigInt::from);
    let dp = BigInt::from(2);
    let dd = BigInt::from(4);
    let verify = |primal: &[BigInt], dual: &[BigInt]| {
        problem.verify(Certificate {
            primal,
            dual,
            primal_denominator: &dp,
            dual_denominator: &dd,
        })
    };
    assert_eq!(problem.columns(), 17);
    assert_eq!(problem.rows().len(), 11);
    assert_eq!(problem.error_column(), 2);
    let certified = verify(&primal, &dual).unwrap();
    assert_eq!(certified.numerator, 5.into());
    assert_eq!(certified.denominator, 10.into());
    for row in &source {
        assert_eq!(
            certified.kernel.simulate(row).unwrap(),
            [5, 5].map(BigInt::from)
        );
    }

    let mut changed = primal.clone();
    changed[2] -= 1;
    assert!(matches!(
        verify(&changed, &dual),
        Err(CertificateError::PrimalEquality { row: 5 })
    ));
    changed[2] = (-1).into();
    assert!(matches!(
        verify(&changed, &dual),
        Err(CertificateError::NegativePrimal { column: 2 })
    ));
    let mut changed = dual.clone();
    changed[1] = 1.into();
    assert!(matches!(
        verify(&primal, &changed),
        Err(CertificateError::DualInequality { .. })
    ));
    assert!(matches!(
        verify(&primal, &[BigInt::ZERO; 11]),
        Err(CertificateError::DualityGap)
    ));
    assert!(matches!(
        verify(&primal[..16], &dual),
        Err(CertificateError::DimensionMismatch)
    ));
}

#[test]
fn zero_error_garbling_checks_original_experiment_coefficients() {
    let source = vec![vec![4.into(), 0.into()], vec![0.into(), 4.into()]];
    let target = vec![vec![3.into(), 1.into()], vec![1.into(), 3.into()]];
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let mut primal = vec![BigInt::ZERO; problem.columns()];
    primal[..4].clone_from_slice(&[3, 1, 1, 3].map(BigInt::from));
    let dual = vec![BigInt::ZERO; problem.rows().len()];
    let dp = 4.into();
    let dd = 1.into();
    let cert = || Certificate {
        primal: &primal,
        dual: &dual,
        primal_denominator: &dp,
        dual_denominator: &dd,
    };
    let result = problem.verify(cert()).unwrap();
    assert_eq!(result.numerator, BigInt::ZERO);
    for (row, expected) in source.iter().zip(&target) {
        assert_eq!(
            result.kernel.simulate(row).unwrap(),
            expected.iter().map(|x| x * &dp).collect::<Vec<_>>()
        );
    }
    assert!(matches!(
        DeficiencyLp::new(&source, &source).unwrap().verify(cert()),
        Err(CertificateError::PrimalEquality { .. })
    ));
    assert!(matches!(
        problem.verify(Certificate {
            dual_denominator: &BigInt::ZERO,
            ..cert()
        }),
        Err(CertificateError::NonpositiveDenominator)
    ));
}

#[test]
fn rejects_experiment_shape_and_mass_errors() {
    let source = vec![vec![1.into()], vec![1.into()]];
    assert_eq!(
        DeficiencyLp::new(&[], &[]).err(),
        Some(ProblemError::EmptyExperiment)
    );
    assert_eq!(
        DeficiencyLp::new(&source, &source[..1]).err(),
        Some(ProblemError::ParameterCountMismatch)
    );
    for (bad, error) in [
        (
            vec![1.into(), 0.into()],
            ProblemError::RaggedExperiment { parameter: 1 },
        ),
        (
            vec![2.into()],
            ProblemError::InconsistentMass { parameter: 1 },
        ),
        (
            vec![(-1).into()],
            ProblemError::NegativeMass { parameter: 1 },
        ),
    ] {
        assert_eq!(
            DeficiencyLp::new(&source, &[vec![1.into()], bad]).err(),
            Some(error)
        );
    }
}
