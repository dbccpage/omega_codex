use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use omega_codex_kernels::gauge_selection::gs000_coord_additivity::l1_norm;
use omega_codex_kernels::po::core_types::{q, qv};
use omega_codex_kernels::po::dual_certifier::{
    solve_projection_obstruction, verify_dual_witness_certificate,
};
use omega_codex_kernels::po::finite_signature::FiniteSignature;
use omega_codex_kernels::po::simplicial::SimplicialComplex;

fn check_certificate(complex: &SimplicialComplex, cochain: &[i64], signature: &FiniteSignature) {
    let w = qv(cochain);
    let d0 = complex.coboundary_matrix(0);
    let cert = solve_projection_obstruction(&d0, &w, None).unwrap();
    verify_dual_witness_certificate(&cert, &d0, &w).unwrap();
    assert_eq!(
        cert.primal_value,
        BigInt::from(signature.phi1.clone()).into()
    );
    let charge = complex.coboundary_matrix(1).matvec(&w).unwrap();
    assert_eq!(
        l1_norm(&charge),
        BigInt::from(signature.gamma2.clone()).into()
    );
}

#[test]
fn tfqm_two_complexes() {
    let triangle = SimplicialComplex::triangle();
    let sample = FiniteSignature::filled_triangle(&[1, 1, 0].map(BigInt::from));
    assert_eq!(
        sample.classical_residual(),
        Some((2u32.into(), 2u32.into()))
    );
    // Codex orders the triangle edges as 01, 02, 12.
    check_certificate(&triangle, &[1, 0, 1], &sample);
    let repair = triangle
        .coboundary_matrix(0)
        .matvec(&qv(&[0, 1, 0]))
        .unwrap();
    let residual: Vec<_> = qv(&[1, 0, 1])
        .into_iter()
        .zip(repair)
        .map(|(w, df)| w - df)
        .collect();
    assert_eq!(residual, qv(&[0, 0, 2]));
    assert_eq!(
        triangle
            .coboundary_matrix(1)
            .matvec(&qv(&[0, 1, 0]))
            .unwrap(),
        vec![q(-1)]
    );

    let zero = FiniteSignature::filled_triangle(&[0, 0, 0].map(BigInt::from));
    assert_eq!(zero.classical_residual(), Some((0u32.into(), 1u32.into())));
    check_certificate(&triangle, &[0, 0, 0], &zero);

    let cycle = SimplicialComplex::cycle(4).unwrap();
    // Convert 01,12,23,30 to 01,03,12,23, reversing 30.
    for edges in [[1, 0, 0, 0], [3, -1, 4, -2], [1, 2, 3, -6]] {
        let sig = FiniteSignature::unfilled_four_cycle(&edges.map(BigInt::from));
        let [a, b, c, d] = edges;
        check_certificate(&cycle, &[a, -d, b, c], &sig);
        let denominator = if sig.phi1.is_zero() {
            BigUint::from(1u32)
        } else {
            sig.phi1.clone()
        };
        assert_eq!(sig.classical_residual(), Some((0u32.into(), denominator)));
    }
    let unit = FiniteSignature::unfilled_four_cycle(&[1, 0, 0, 0].map(BigInt::from));
    assert_eq!(unit.phi1, BigUint::from(1u32));
    assert_eq!(unit.classical_residual(), Some((0u32.into(), 1u32.into())));
    let refused = FiniteSignature {
        phi1: 0u32.into(),
        gamma2: 1u32.into(),
    };
    assert_eq!(refused.classical_residual(), None);
}

#[test]
fn tfqm_triangle_repair_box() {
    let triangle = SimplicialComplex::triangle();
    let d0 = triangle.coboundary_matrix(0);
    let d1 = triangle.coboundary_matrix(1);
    for a in -8..=8 {
        for b in -8..=8 {
            let gauge = d0.matvec(&qv(&[0, a, a + b])).unwrap();
            let residual: Vec<_> = qv(&[1, 0, 1])
                .into_iter()
                .zip(gauge)
                .map(|(w, df)| w - df)
                .collect();
            assert_eq!(d1.matvec(&residual).unwrap(), vec![q(2)]);
            assert!(l1_norm(&residual) >= q(2));
        }
    }
}
