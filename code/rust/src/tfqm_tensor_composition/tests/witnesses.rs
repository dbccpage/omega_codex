//! Exact formula, separation and calibration-mutation checks; not an SVD proof.
//! One-for-one port of the retired Python test suite for tensor_composition.
use tfqm_tensor_composition::*;

fn gv(v: &[i64]) -> Vec<G> {
    v.iter().map(|&x| G::int(x)).collect()
}

fn ket(k: usize, n: usize) -> Vec<G> {
    (0..n).map(|j| G::int((j == k) as i64)).collect()
}

#[test]
fn fiducial_projectors_are_a_real_basis() {
    for d in 1..=4 {
        let basis = fiducial_projectors(d).unwrap();
        assert_eq!(basis.len(), d * d);
        for p in &basis {
            assert_eq!(&multiply(p, p).unwrap(), p);
            assert_eq!(trace(p).unwrap(), G::one());
        }
        let coords: Vec<_> = basis.iter().map(|p| hermitian_coordinates(p).unwrap()).collect();
        assert_eq!(real_rank(&coords).unwrap(), d * d);
    }
}

#[test]
fn product_statistics_span_full_hermitian_coordinates() {
    for (n, m) in [(1, 3), (2, 2), (2, 3), (3, 2)] {
        let mut coords = Vec::new();
        for a in fiducial_projectors(n).unwrap() {
            for b in fiducial_projectors(m).unwrap() {
                coords.push(hermitian_coordinates(&tensor(&a, &b).unwrap()).unwrap());
            }
        }
        assert_eq!(real_rank(&coords).unwrap(), (n * m) * (n * m));
    }
}

#[test]
fn controlled_shift_is_unitary_with_the_stated_action() {
    for (n, m) in [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)] {
        let c = controlled_shift(n, m).unwrap();
        assert_eq!(multiply(&adjoint(&c).unwrap(), &c).unwrap(), identity(n * m).unwrap());
        for a in 0..n {
            for b in 0..m {
                let inp = outer(&ket(a * m + b, n * m)).unwrap();
                let out = outer(&ket(a * m + (a + b) % m, n * m)).unwrap();
                assert_eq!(conjugate(&c, &inp).unwrap(), out);
            }
        }
    }
}

#[test]
fn controlled_shift_prepares_declared_schmidt_coefficients() {
    let cases: Vec<(Vec<G>, usize)> = vec![
        (vec![G::real(q(3, 5)), G::new(q(0, 1), q(4, 5))], 3),
        (vec![G::real(q(1, 3)), G::real(q(2, 3)), G::new(q(0, 1), q(2, 3))], 5),
    ];
    for (coeff, m) in cases {
        let n = coeff.len();
        let total = coeff.iter().fold(q(0, 1), |s, z| s + z.norm_sq());
        assert_eq!(total, q(1, 1));
        let inp = tensor(&outer(&coeff).unwrap(), &outer(&ket(0, m)).unwrap()).unwrap();
        let mut target = Vec::new();
        for a in 0..n {
            for b in 0..m {
                target.push(if a == b { coeff[a].clone() } else { G::zero() });
            }
        }
        assert_eq!(conjugate(&controlled_shift(n, m).unwrap(), &inp).unwrap(), outer(&target).unwrap());
    }
}

fn bell_and_swap() -> (Matrix, Matrix) {
    let bell = scale(&G::real(q(1, 2)), &outer(&gv(&[1, 0, 0, 1])).unwrap()).unwrap();
    let swap = partial_transpose_first(&bell, 2, 2).unwrap();
    (bell, swap)
}

#[test]
fn minimum_cone_excluded_by_one_coherent_gate() {
    let (bell, swap) = bell_and_swap();
    let plus = scale(&G::real(q(1, 2)), &outer(&gv(&[1, 1])).unwrap()).unwrap();
    let separable = tensor(&plus, &outer(&gv(&[1, 0])).unwrap()).unwrap();
    assert_eq!(conjugate(&controlled_shift(2, 2).unwrap(), &separable).unwrap(), bell);
    // The partial transpose of every separable positive operator is PSD; this one is not.
    assert_eq!(quadratic(&swap, &gv(&[0, 1, -1, 0])).unwrap(), G::int(-1));
}

#[test]
fn maximum_cone_witness_has_positive_product_tests_but_negative_orbit_test() {
    let (_, swap) = bell_and_swap();
    let vectors: Vec<Vec<G>> = vec![
        gv(&[1, 0]),
        gv(&[0, 1]),
        gv(&[1, 1]),
        vec![G::one(), G::i()],
        vec![G::real(q(3, 5)), G::real(q(4, 5))],
    ];
    for a in &vectors {
        for b in &vectors {
            let overlap = a.iter().zip(b).fold(G::zero(), |s, (x, y)| s.add(&x.conj().mul(y)));
            let ab: Vec<G> = a.iter().flat_map(|x| b.iter().map(move |y| x.mul(y))).collect();
            assert_eq!(quadratic(&swap, &ab).unwrap(), G::real(overlap.norm_sq() / q(2, 1)));
        }
    }
    let c = controlled_shift(2, 2).unwrap();
    // This product seed is mapped to the antisymmetric vector by C.
    let pulled = conjugate(&adjoint(&c).unwrap(), &swap).unwrap();
    assert_eq!(quadratic(&pulled, &gv(&[0, 1, 0, -1])).unwrap(), G::int(-1));
}

#[test]
fn full_calibration_rejects_twisted_gate_despite_same_classical_truth_table() {
    let c = controlled_shift(2, 2).unwrap();
    let ordinary = |s: &Matrix| conjugate(&c, s);
    let twisted = |s: &Matrix| twisted_gate(&c, s, 2, 2);
    for k in 0..4 {
        let classical = outer(&ket(k, 4)).unwrap();
        assert_eq!(ordinary(&classical).unwrap(), twisted(&classical).unwrap());
    }
    assert_ne!(calibration_table(ordinary, 2, 2).unwrap(), calibration_table(twisted, 2, 2).unwrap());
    let (bell, swap) = bell_and_swap();
    assert_eq!(partial_transpose_first(&swap, 2, 2).unwrap(), bell);
}

#[test]
fn dephasing_mutation_passes_truth_table_but_fails_coherent_calibration() {
    let c = controlled_shift(2, 2).unwrap();
    let ordinary = |s: &Matrix| conjugate(&c, s);
    let dephased = |s: &Matrix| -> R<Matrix> {
        let a = conjugate(&c, s)?;
        Ok((0..4).map(|i| (0..4).map(|j| if i == j { a[i][j].clone() } else { G::zero() }).collect()).collect())
    };
    for k in 0..4 {
        let classical = outer(&ket(k, 4)).unwrap();
        assert_eq!(ordinary(&classical).unwrap(), dephased(&classical).unwrap());
    }
    assert_ne!(calibration_table(ordinary, 2, 2).unwrap(), calibration_table(dephased, 2, 2).unwrap());
}

#[test]
fn exact_input_and_shape_boundaries() {
    // Floats and booleans cannot be passed: the scalar type is exact by construction.
    assert_eq!(controlled_shift(0, 2), Err(TensorError::Dimension));
    assert_eq!(controlled_shift(2, 0), Err(TensorError::Dimension));
    assert_eq!(partial_transpose_first(&identity(3).unwrap(), 2, 2), Err(TensorError::BipartiteShape));
    let anti = vec![vec![G::zero(), G::i()], vec![G::i(), G::zero()]];
    assert_eq!(hermitian_coordinates(&anti), Err(TensorError::NotHermitian));
    assert_eq!(multiply(&matrix(&[vec![1, 0]]).unwrap(), &matrix(&[vec![1]]).unwrap()), Err(TensorError::ProductShape));
    assert_eq!(matrix(&[]), Err(TensorError::Shape));
    assert_eq!(matrix(&[vec![1, 2], vec![3]]), Err(TensorError::Shape));
    assert_eq!(outer(&[]), Err(TensorError::Shape));
    assert_eq!(trace(&matrix(&[vec![1, 2]]).unwrap()), Err(TensorError::NotSquare));
    assert_eq!(real_rank(&[]), Err(TensorError::Shape));
    assert_eq!(identity(0), Err(TensorError::Dimension));
}

#[test]
fn rank_skips_zero_columns_and_dependent_rows() {
    let r = |rows: &[&[i64]]| -> Vec<Vec<Q>> { rows.iter().map(|row| row.iter().map(|&x| q(x, 1)).collect()).collect() };
    assert_eq!(real_rank(&r(&[&[0, 1, 2], &[0, 2, 4]])).unwrap(), 1);
    assert_eq!(real_rank(&r(&[&[1, 0, 2], &[2, 0, 5]])).unwrap(), 2);
    assert_eq!(real_rank(&r(&[&[0, 0], &[0, 0]])).unwrap(), 0);
}
