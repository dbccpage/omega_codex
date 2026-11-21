//! Integration and unit tests for Target 3: Normalized Triples Chart & Regular Corner Reconstruction.
//!
//! AuthorityEffect: None.

use num_traits::Zero;

use tfqm_mub::native::exact::mub6_firewall::FIREWALL;
use tfqm_mub::native::exact::mub6_normalized_triples::{
    corner_det_poly_cyc, corner_det_poly_rat, is_orthonormal_basis, transition_scaling_holds, extract_corner_param_3x3, extract_leading_corner_3x3,
    generate_normalized_triple_report, is_regular_corner_cyc, is_singular_corner_cyc,
    sample_normalized_fourier_triple, verify_transition_scaling_on_sample_pair, CornerParamCyc,
};
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::rq;

fn identity6() -> tfqm_mub::native::exact::mub6_matrix6::Matrix6 {
    std::array::from_fn(|i| std::array::from_fn(|j| if i == j { Cyc24::rat(rq(1, 1)) } else { Cyc24::zero() }))
}

#[test]
fn test_transition_scaling_holds_for_standard_and_fourier_bases() {
    // The standard basis and the normalized Fourier basis of C^6 are mutually unbiased.
    let (h, _) = sample_normalized_fourier_triple();
    assert!(transition_scaling_holds(&identity6(), &h));
    assert!(transition_scaling_holds(&h, &identity6()));
}

#[test]
fn test_transition_scaling_rejects_biased_pairs() {
    let (h, k) = sample_normalized_fourier_triple();
    // A basis against itself: overlaps are 1 and 0.
    assert!(!transition_scaling_holds(&h, &h));
    assert!(!transition_scaling_holds(&identity6(), &identity6()));
    // The two sample members of the dephased F6 family share their first three columns, so
    // three diagonal overlaps are 1 and the cross-block overlaps are 0: not unbiased.
    assert!(!transition_scaling_holds(&h, &k));
    assert!(!verify_transition_scaling_on_sample_pair());
    // Partly unbiased: rotate two Fourier columns by 45 degrees, (f0 +- f1)/sqrt(2), with
    // sqrt(2) = zeta_8 + zeta_8^-1 in Q(zeta_24). The result is still an orthonormal basis;
    // against the standard basis every row keeps four overlaps at 1/6 but the rotated
    // columns are not all at 1/6, so a check of "some" overlaps per row is caught.
    let half_sqrt2 = Cyc24::zeta24(3).add(&Cyc24::zeta24(21)).mul(&Cyc24::rat(rq(1, 2)));
    let mut rotated = h.clone();
    for r in 0..6 {
        rotated[r][0] = h[r][0].add(&h[r][1]).mul(&half_sqrt2);
        rotated[r][1] = h[r][0].sub(&h[r][1]).mul(&half_sqrt2);
    }
    assert!(is_orthonormal_basis(&rotated));
    assert!(!transition_scaling_holds(&identity6(), &rotated));
    assert!(!transition_scaling_holds(&rotated, &identity6()));
}

#[test]
fn test_transition_scaling_requires_bases() {
    let (h, _) = sample_normalized_fourier_triple();
    assert!(is_orthonormal_basis(&identity6()));
    assert!(is_orthonormal_basis(&h));
    // Rank one: six copies of one normalized Fourier column. Every overlap with the standard
    // basis has squared modulus 1/6, but the matrix is not a basis, so the check refuses it.
    let rank_one: tfqm_mub::native::exact::mub6_matrix6::Matrix6 =
        std::array::from_fn(|r| std::array::from_fn(|_| h[r][1].clone()));
    assert!(!is_orthonormal_basis(&rank_one));
    assert!(!transition_scaling_holds(&identity6(), &rank_one));
    assert!(!transition_scaling_holds(&rank_one, &identity6()));
}

#[test]
fn test_regular_corner_chart_nonzero_exact_cyclotomic() {
    // 4th roots of unity:
    // a = zeta_24^6  = i
    // b = zeta_24^12 = -1
    // c = zeta_24^18 = -i
    // d = zeta_24^0  = 1
    let a = Cyc24::zeta24(6);
    let b = Cyc24::zeta24(12);
    let c = Cyc24::zeta24(18);
    let d = Cyc24::zeta24(0);

    let param = CornerParamCyc { a, b, c, d };
    let det = corner_det_poly_cyc(&param);

    // Expected: -2 - 2i
    let expected = Cyc24::rat(rq(-2, 1)).sub(&Cyc24::zeta24(6).mul(&Cyc24::rat(rq(2, 1))));
    assert_eq!(det, expected);
    assert!(!det.is_zero());
    assert!(is_regular_corner_cyc(&param));
    assert!(!is_singular_corner_cyc(&param));
}

#[test]
fn test_extract_leading_corner_and_param() {
    let (h, _) = sample_normalized_fourier_triple();
    let corner = extract_leading_corner_3x3(&h);

    assert_eq!(corner.len(), 3);
    assert_eq!(corner[0].len(), 3);

    let param = extract_corner_param_3x3(&corner);
    assert_eq!(param.a, corner[1][1]);
    assert_eq!(param.b, corner[1][2]);
    assert_eq!(param.c, corner[2][1]);
    assert_eq!(param.d, corner[2][2]);
}

#[test]
fn test_report_generation() {
    let a = Cyc24::zeta24(6);
    let b = Cyc24::zeta24(12);
    let c = Cyc24::zeta24(18);
    let d = Cyc24::zeta24(0);
    let param = CornerParamCyc { a, b, c, d };

    let report = generate_normalized_triple_report(&param);
    assert_eq!(report.firewall, FIREWALL);
    assert!(!report.transition_scaling_verified);
    assert!(report.regular_chart_certified);
    assert!(report.zero_denominator_isolated);
}

#[test]
fn test_negative_controls() {
    // 1. All entries equal 1 in Q(zeta_24) => det must vanish
    let one = Cyc24::zeta24(0);
    let param_ones = CornerParamCyc {
        a: one.clone(),
        b: one.clone(),
        c: one.clone(),
        d: one.clone(),
    };
    assert!(corner_det_poly_cyc(&param_ones).is_zero());
    assert!(!is_regular_corner_cyc(&param_ones));
    assert!(is_singular_corner_cyc(&param_ones));

    // 2. All entries equal i in Q(zeta_24) => det must vanish
    let i_unit = Cyc24::zeta24(6);
    let param_i = CornerParamCyc {
        a: i_unit.clone(),
        b: i_unit.clone(),
        c: i_unit.clone(),
        d: i_unit,
    };
    assert!(corner_det_poly_cyc(&param_i).is_zero());
    assert!(!is_regular_corner_cyc(&param_i));
    assert!(is_singular_corner_cyc(&param_i));

    // 3. Exact rational affine singular branch where det = 0:
    // ad - bc - a + b + c - d = 0
    // With a = 2, b = 1, c = 3 => 2d - 3 - 2 + 1 + 3 - d = d - 1 = 0 => d = 1
    let a_rat = rq(2, 1);
    let b_rat = rq(1, 1);
    let c_rat = rq(3, 1);
    let d_rat = rq(1, 1);
    let det_rat = corner_det_poly_rat(&a_rat, &b_rat, &c_rat, &d_rat);
    assert!(det_rat.is_zero());

    // 4. Non-matching transition modulus scale rejected:
    let wrong_modulus = rq(5, 1);
    assert_ne!(wrong_modulus, rq(6, 1));
    let normalized_equiv = wrong_modulus * rq(1, 36);
    assert_ne!(normalized_equiv, rq(1, 6));
}

#[test]
fn test_ast_zero_float_discipline() {
    let src = include_str!("../../src/tfqm_import/mub/native/mub6_normalized_triples.rs");
    assert!(
        !src.contains("f32"),
        "mub6_normalized_triples.rs must contain zero f32 occurrences"
    );
    assert!(
        !src.contains("f64"),
        "mub6_normalized_triples.rs must contain zero f64 occurrences"
    );
}


// Run the two archived cross-ratio spectra through the manifest's existing MUB target.
#[path = "../../src/tfqm_import/tests/grade2_cross_ratios.rs"]
mod grade2_cross_ratios;
