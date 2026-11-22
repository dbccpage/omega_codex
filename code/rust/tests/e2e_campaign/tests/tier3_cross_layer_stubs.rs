//! Tier 3 Opaque-Box Cross-Layer Integration Tests (`L0 -> L7`).
//!
//! Targets post-migration canonical crate paths and public contracts for
//! `STUB-01..02`, `CONS-01..05`, `F5` domain extractions, and refusal/negative-control
//! paths. Invoked only in Tier 3/4 via:
//! `cargo test --offline -j 1 --manifest-path code/rust/tests/e2e_campaign/Cargo.toml`
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::{BigRational, Ratio};

use algebraic_fields::linear_algebra::bareiss_det::{RationalBudget, RationalError, RationalLimits};
use e2e_campaign::{validate_layer_descriptor, CampaignEnvelopeError, E2E_CAMPAIGN_SCHEMA};
use engine_category_theory::vec_category::{VecCategory, VecCategoryError};
use engine_finite_probability::verify_distribution_sum;
use engine_higher_category_theory::a_infinity::GradedElement;
use engine_higher_category_theory::error::HigherCategoryError;
use engine_higher_category_theory::quasi_category::{
    nerve_quasi_category, BoundaryError27bc05b5, BoundaryRecord27bc05b5, CompositionType,
};
use engine_higher_category_theory::simplicial_set::SimplicialSet;
use engine_holonomy::{ClosedDisplacement, WalkError};
use engine_kernel::parity::Parity;
use engine_kernel::resource_limits::OperationLimits;
use engine_kernel::{certify_canonical_rational, to_canonical_string, CanonicalRationalError};
use engine_quantum_physics::regge_walk::regular_hinges;
#[cfg(feature = "full_migration")]
use engine_state::published_series_agreement::{
    validate_published_series_matrix_v1, PublishedSeriesAgreementError,
};
#[cfg(feature = "full_migration")]
use engine_wdp::fenchel_duality::WeightedComplex;
use lggr_evaluation::{check_soundness, verify_unsoundness_witness, LggrSoundnessError};
use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::linear_algebra::vec_types::{VecMor, VecOb, VecSymbolicError};
use omega_general_relativity::{EdgeCountError, SimplexEdgeCount};
#[cfg(feature = "full_migration")]
use omega_mub::verify_mub_crate_invariants;
#[cfg(feature = "full_migration")]
use omega_qed::dirac_gamma_admission::{CliffordFamily, DiracError};

#[test]
fn e2e_campaign_envelope_descriptor_validates_and_refuses_empty() {
    assert_eq!(E2E_CAMPAIGN_SCHEMA, "omega-codex-rust-e2e-campaign/v1");
    assert_eq!(validate_layer_descriptor("L0..L7", 12), Ok(()));
    assert_eq!(
        validate_layer_descriptor("   ", 1),
        Err(CampaignEnvelopeError::EmptyLayerName)
    );
    assert_eq!(
        validate_layer_descriptor("L3", 0),
        Err(CampaignEnvelopeError::ZeroCheckCount)
    );
}

#[test]
fn stub01_parity_from_degree_and_boundaries() {
    assert_eq!(Parity::from_degree(0), Parity::Even);
    assert_eq!(Parity::from_degree(1), Parity::Odd);
    assert_eq!(Parity::from_degree(2), Parity::Even);
    assert_eq!(Parity::from_degree(-1), Parity::Odd);
    assert_eq!(Parity::from_degree(-2), Parity::Even);
    assert_eq!(Parity::from_degree(-3), Parity::Odd);
    assert_eq!(Parity::from_degree(isize::MIN), Parity::Even);
    assert_eq!(Parity::from_degree(isize::MAX), Parity::Odd);

    assert!(Parity::Even.is_even());
    assert!(!Parity::Even.is_odd());
    assert!(Parity::Odd.is_odd());
    assert!(!Parity::Odd.is_even());

    assert_eq!(i64::from(Parity::Even.sign()), 1);
    assert_eq!(i64::from(Parity::Odd.sign()), -1);

    assert_eq!(Parity::Even.flip(), Parity::Odd);
    assert_eq!(Parity::Odd.flip(), Parity::Even);
    assert_eq!(Parity::Even.flip().flip(), Parity::Even);
    assert_eq!(Parity::Odd.flip().flip(), Parity::Odd);
}

#[test]
fn stub01_parity_algebra_koszul_and_display() {
    assert_eq!(Parity::Even + Parity::Even, Parity::Even);
    assert_eq!(Parity::Even + Parity::Odd, Parity::Odd);
    assert_eq!(Parity::Odd + Parity::Even, Parity::Odd);
    assert_eq!(Parity::Odd + Parity::Odd, Parity::Even);

    assert_eq!(Parity::Even ^ Parity::Even, Parity::Even);
    assert_eq!(Parity::Even ^ Parity::Odd, Parity::Odd);
    assert_eq!(Parity::Odd ^ Parity::Even, Parity::Odd);
    assert_eq!(Parity::Odd ^ Parity::Odd, Parity::Even);

    // Koszul sign (-1)^{ab}: -1 iff both degrees are odd.
    assert_eq!(Parity::koszul_sign(0, 0), 1);
    assert_eq!(Parity::koszul_sign(1, 0), 1);
    assert_eq!(Parity::koszul_sign(2, 1), 1);
    assert_eq!(Parity::koszul_sign(1, 1), -1);
    assert_eq!(Parity::koszul_sign(-1, -1), -1);
    assert_eq!(Parity::koszul_sign(-1, -2), 1);
    assert_eq!(Parity::koszul_sign(isize::MAX, isize::MAX), -1);
    assert_eq!(Parity::koszul_sign(isize::MIN, isize::MAX), 1);
    assert_eq!(
        Parity::koszul_sign(-3, 5),
        Parity::koszul_sign(5, -3),
        "Koszul sign must be symmetric in degree parity product"
    );

    let even_text = format!("{}", Parity::Even);
    let odd_text = format!("{}", Parity::Odd);
    assert!(!even_text.is_empty());
    assert!(!odd_text.is_empty());
    assert_ne!(even_text, odd_text);
}

#[test]
fn stub01_kernel_exact_rational_and_zero_denominator_refusal() {
    let val = certify_canonical_rational(6, 8)
        .expect("nonzero denominator must certify reduced canonical rational");
    assert_eq!(to_canonical_string(&val), "3/4");

    let zero_denom = certify_canonical_rational(1, 0);
    assert_eq!(zero_denom, Err(CanonicalRationalError::ZeroDenominator));
}

#[test]
fn stub02_quasi_category_nerve_and_negative_controls() {
    let qc = nerve_quasi_category("Arrow", &[0, 1, 2], &[(0, 1), (1, 2), (0, 2)]);
    assert_eq!(qc.objects().len(), 3);
    assert_eq!(qc.hom(0, 1).len(), 1);
    assert_eq!(qc.hom(1, 2).len(), 1);
    assert_eq!(qc.hom(0, 2).len(), 1);

    // Negative control: backward hom(1, 0) must be empty.
    assert!(qc.hom(1, 0).is_empty());
    assert!(qc.hom(2, 0).is_empty());

    let f = qc.hom(0, 1)[0];
    let g = qc.hom(1, 2)[0];
    assert_eq!(qc.classify_composition(f, g), CompositionType::Strict);

    // Negative control: non-composable pair (g: 1->2, f: 0->1) must be Obstructed.
    assert_eq!(qc.classify_composition(g, f), CompositionType::Obstructed);
    assert_eq!(qc.homotopy_category_rank(), (3, 3));
    assert_eq!(qc.dimension(), 2);
    assert_eq!(qc.euler_characteristic(), 1);

    let point = nerve_quasi_category("Point", &[0], &[]);
    assert_eq!(point.euler_characteristic(), 1);

    let path = nerve_quasi_category("Path", &[0, 1], &[(0, 1)]);
    assert_eq!(path.homotopy_category_rank(), (2, 1));

    // Boundary negative controls.
    assert_eq!(
        BoundaryRecord27bc05b5::try_admit(0, 8),
        Err(BoundaryError27bc05b5::EmptyAdmission)
    );
    assert_eq!(
        BoundaryRecord27bc05b5::try_admit(1, 0),
        Err(BoundaryError27bc05b5::CapacityZero)
    );
    assert_eq!(
        BoundaryRecord27bc05b5::try_admit(9, 8),
        Err(BoundaryError27bc05b5::ExceedsCapacity {
            admitted_items: 9,
            capacity_bound: 8
        })
    );
}

#[test]
fn stub02_a_infinity_graded_element_parity_and_koszul() {
    let odd_neg = GradedElement::<i64>::new(3, -3, "alpha");
    let odd_pos = GradedElement::<i64>::new(5, 1, "beta");
    let even_neg = GradedElement::<i64>::new(7, -2, "gamma");

    assert_eq!(odd_neg.parity(), Parity::Odd);
    assert_eq!(odd_pos.parity(), Parity::Odd);
    assert_eq!(even_neg.parity(), Parity::Even);

    assert_eq!(odd_neg.koszul_sign(&odd_pos), -1);
    assert_eq!(odd_neg.koszul_sign(&even_neg), 1);
    assert_eq!(even_neg.koszul_sign(&odd_pos), 1);

    let negated = odd_neg.negate();
    assert_eq!(negated.coefficient, -3);
    assert_eq!(negated.degree, -3);
    assert!(!negated.is_zero());

    let zeroed = odd_neg.scale(&0);
    assert!(zeroed.is_zero());
}

#[test]
fn stub02_simplicial_set_face_refusal_negative_control() {
    let limits = OperationLimits::default();
    let mut sset = SimplicialSet::new(2, &limits)
        .expect("default operation limits must construct dim-2 simplicial set");
    sset.add_simplex(0, "v0", &limits)
        .expect("adding vertex v0 must succeed");
    let dup = sset.add_simplex(0, "v0", &limits);
    assert_eq!(
        dup,
        Err(HigherCategoryError::DuplicateCell {
            id: "v0".to_owned()
        })
    );
    let zero_face = sset.set_face(0, 0, "v0", "v0");
    assert!(matches!(
        zero_face,
        Err(HigherCategoryError::BoundaryMismatch { .. })
    ));
}

#[test]
fn cons01_vec_category_and_monoidal_cross_layer() {
    let cat = VecCategory;
    let u = VecOb::new_checked(2, "U").expect("valid non-empty VecOb");
    let v = VecOb::new_checked(3, "V").expect("valid non-empty VecOb");
    let w = VecOb::new_checked(5, "W").expect("valid non-empty VecOb");
    let z = VecOb::new_checked(7, "Z").expect("valid non-empty VecOb");

    // Negative control: whitespace-only object name must be refused.
    assert_eq!(
        VecOb::new_checked(2, "   "),
        Err(VecSymbolicError::EmptyObjectName)
    );

    let f = VecMor::new_checked(u.clone(), v.clone(), "f").expect("valid morphism f");
    let g = VecMor::new_checked(v.clone(), w.clone(), "g").expect("valid morphism g");
    let h = VecMor::new_checked(w.clone(), z.clone(), "h").expect("valid morphism h");

    let fg = cat
        .compose_checked(&f, &g)
        .expect("composable f: U->V, g: V->W must compose");
    assert_eq!(fg.src(), &u);
    assert_eq!(fg.tgt(), &w);

    // Negative control: non-composable g (V->W) ; f (U->V) must fail with SourceTargetMismatch.
    assert_eq!(
        cat.compose_checked(&g, &f),
        Err(VecCategoryError::SourceTargetMismatch {
            left_target: w.clone(),
            right_source: u.clone(),
        })
    );

    let fgh = cat
        .associate_checked(&f, &g, &h)
        .expect("nonzero dimensions satisfy associativity check");
    assert_eq!(fgh.src(), &u);
    assert_eq!(fgh.tgt(), &z);

    let uv = cat
        .tensor_ob_checked(&u, &v)
        .expect("2 * 3 tensor product must succeed");
    assert_eq!(uv.dim(), 6);
    let left_unit = cat
        .left_unitor_checked(&v)
        .expect("left unitor I (x) V -> V must construct");
    assert_eq!(left_unit.tgt(), &v);

    // Negative control: zero-dimensional space must fail positive-volume associativity check.
    let zero_ob = VecOb::new_checked(0, "Zero").expect("zero dim symbolic object allowed");
    let fz = VecMor::new_checked(zero_ob.clone(), v.clone(), "fz").expect("fz");
    assert_eq!(
        cat.associate_checked(&fz, &g, &h),
        Err(VecCategoryError::Dimension)
    );
}

#[test]
fn f5_l5_quantum_physics_regge_walk() {
    // Quantum physics regge_walk: flat regular hexagon (valence 6) has ~0 deficit.
    let flat = regular_hinges(6, 1.0).expect("valence 6 regular hinge must compute");
    assert!(flat.deficits[0].abs() < 1e-12);
    assert!(flat.triangle_area > 0.0);

    // Negative control: valence < 3 refused.
    let bad_valence = regular_hinges(2, 1.0);
    assert!(bad_valence.is_err());
}

#[cfg(feature = "full_migration")]
#[test]
fn cons03_omega_qed_and_quantum_physics_cross_layer() {
    let dirac = CliffordFamily::dirac();
    let weyl = CliffordFamily::weyl();
    assert_eq!(dirac.gammas().len(), 4);
    assert_eq!(weyl.gammas().len(), 4);

    // Negative control: empty Clifford family refused.
    assert_eq!(CliffordFamily::admit(vec![], vec![]), Err(DiracError::Empty));

    // Quantum physics regge_walk: flat regular hexagon (valence 6) has ~0 deficit.
    let flat = regular_hinges(6, 1.0).expect("valence 6 regular hinge must compute");
    assert!(flat.deficits[0].abs() < 1e-12);
    assert!(flat.triangle_area > 0.0);

    // Negative control: valence < 3 refused.
    let bad_valence = regular_hinges(2, 1.0);
    assert!(bad_valence.is_err());
}

#[test]
fn cons04_engine_holonomy_closed_displacement_and_refusals() {
    let closed = ClosedDisplacement::try_closed(4, &[1, 1, 2])
        .expect("1 + 1 + 2 == 4 == 0 mod 4 must form closed displacement");
    assert_eq!(closed.residue(), 0);

    // Negative controls: non-closed displacement and zero cyclic order refused.
    let open = ClosedDisplacement::try_closed(4, &[1, 1, 1]);
    assert!(matches!(open, Err(WalkError { .. })));

    let zero_order = ClosedDisplacement::try_closed(0, &[1]);
    assert!(matches!(zero_order, Err(WalkError { .. })));
}

#[test]
fn cons05_finite_probability_distribution_sum_and_refusals() {
    assert!(verify_distribution_sum(&[Ratio::new(1, 3), Ratio::new(2, 3)]));

    // Negative controls: negative weight, non-unit sum, empty slice.
    assert!(!verify_distribution_sum(&[Ratio::new(-1, 2), Ratio::new(3, 2)]));
    assert!(!verify_distribution_sum(&[Ratio::new(1, 2), Ratio::new(1, 3)]));
    assert!(!verify_distribution_sum(&[]));
}

#[test]
fn f5_algebraic_fields_and_general_relativity_cross_layer() {
    let mut budget = RationalBudget::new(RationalLimits {
        max_scalar_ops: 2,
        max_elements: 4,
        max_bits: 64,
    });
    assert_eq!(budget.charge(2), Ok(()));
    assert_eq!(budget.used(), 2);
    assert_eq!(budget.charge(1), Err(RationalError::FuelExhausted));
    assert_eq!(budget.elements(2, 2), Ok(4));
    assert_eq!(budget.elements(3, 2), Err(RationalError::ElementLimit));

    let simplex4 = SimplexEdgeCount::try_complete(5)
        .expect("5-vertex complete 4-simplex has 10 edges");
    assert_eq!(simplex4.edges(), 10);

    // Negative controls: vertices < 2 or > 16 refused.
    assert_eq!(
        SimplexEdgeCount::try_complete(1),
        Err(EdgeCountError::VertexCount { n: 1 })
    );
    assert_eq!(
        SimplexEdgeCount::try_complete(17),
        Err(EdgeCountError::VertexCount { n: 17 })
    );
}

#[test]
fn f5_l4_lggr_soundness_and_witness_equations() {
    let one = BigRational::from_integer(BigInt::from(1));
    let zero = BigRational::from_integer(BigInt::from(0));

    let d = BasicMatrix::from_row_major(
        2,
        2,
        vec![one.clone(), zero.clone(), zero.clone(), one.clone()],
    )
    .expect("2x2 identity D");
    let q_sound = BasicMatrix::from_row_major(
        2,
        2,
        vec![one.clone(), zero.clone(), zero.clone(), one.clone()],
    )
    .expect("2x2 identity Q");
    let q_blind = BasicMatrix::from_row_major(1, 2, vec![one.clone(), zero.clone()])
        .expect("1x2 projection Q dropping second coordinate");
    let q_mismatch = BasicMatrix::from_row_major(1, 3, vec![one.clone(), zero.clone(), zero.clone()])
        .expect("1x3 mismatched Q");

    let sound_report = check_soundness(&d, &q_sound).expect("soundness check must execute");
    assert!(sound_report.is_sound());
    assert_eq!(sound_report.d_rank, 2);
    assert_eq!(sound_report.qd_rank, 2);
    assert!(sound_report.witness().is_none());

    let unsound_report =
        check_soundness(&d, &q_blind).expect("unsound projection must emit witness report");
    assert!(!unsound_report.is_sound());
    assert_eq!(unsound_report.d_rank, 2);
    assert_eq!(unsound_report.qd_rank, 1);

    let witness = unsound_report
        .witness()
        .expect("unsound projection must provide concrete witness");
    assert_eq!(
        verify_unsoundness_witness(&d, &q_blind, witness),
        Ok(true),
        "returned unsoundness witness must pass verify_unsoundness_witness"
    );

    // Independently check defining equations: D*v != 0 and Q*D*v == 0.
    let dv = d
        .checked_mul_vec_with_limit(witness, 1024)
        .expect("D * witness multiplication");
    assert!(
        dv.iter().any(|entry| entry != &zero),
        "unsoundness witness v must satisfy D*v != 0, got {:?}",
        dv
    );
    let qdv = q_blind
        .checked_mul_vec_with_limit(&dv, 1024)
        .expect("Q * (D * witness) multiplication");
    assert!(
        qdv.iter().all(|entry| entry == &zero),
        "unsoundness witness v must satisfy Q*D*v == 0, got {:?}",
        qdv
    );

    // Negative controls: non-witness vector (1, 0) fails witness equation; mismatched matrix refuses.
    assert_eq!(
        verify_unsoundness_witness(&d, &q_blind, &[one.clone(), zero.clone()]),
        Ok(false)
    );
    assert_eq!(
        verify_unsoundness_witness(&d, &q_blind, &[zero.clone(), zero.clone()]),
        Ok(false)
    );
    assert!(matches!(
        check_soundness(&d, &q_mismatch),
        Err(LggrSoundnessError::DimensionMismatch {
            q_cols: 3,
            d_rows: 2
        })
    ));
}

#[cfg(feature = "full_migration")]
#[test]
fn f5_l4_to_l6_lggr_wdp_state_mub_cross_layer() {
    let one = BigRational::from_integer(BigInt::from(1));
    let zero = BigRational::from_integer(BigInt::from(0));

    let d = BasicMatrix::from_row_major(
        2,
        2,
        vec![one.clone(), zero.clone(), zero.clone(), one.clone()],
    )
    .expect("2x2 identity D");
    let q_sound = BasicMatrix::from_row_major(
        2,
        2,
        vec![one.clone(), zero.clone(), zero.clone(), one.clone()],
    )
    .expect("2x2 identity Q");
    let q_blind = BasicMatrix::from_row_major(1, 2, vec![one.clone(), zero.clone()])
        .expect("1x2 projection Q dropping second coordinate");
    let q_mismatch = BasicMatrix::from_row_major(1, 3, vec![one.clone(), zero.clone(), zero.clone()])
        .expect("1x3 mismatched Q");

    let sound_report = check_soundness(&d, &q_sound).expect("soundness check must execute");
    assert!(sound_report.is_sound());
    assert_eq!(sound_report.d_rank, 2);
    assert_eq!(sound_report.qd_rank, 2);
    assert!(sound_report.witness().is_none());

    let unsound_report =
        check_soundness(&d, &q_blind).expect("unsound projection must emit witness report");
    assert!(!unsound_report.is_sound());
    assert_eq!(unsound_report.d_rank, 2);
    assert_eq!(unsound_report.qd_rank, 1);
    let witness = unsound_report
        .witness()
        .expect("unsound projection must emit witness");
    assert_eq!(verify_unsoundness_witness(&d, &q_blind, witness), Ok(true));

    // Negative control: mismatched matrix dimensions must fail closed.
    assert!(matches!(
        check_soundness(&d, &q_mismatch),
        Err(LggrSoundnessError::DimensionMismatch {
            q_cols: 3,
            d_rows: 2
        })
    ));

    // L6 WDP: weighted L1 quotient presentation on a 2-vertex edge.
    let complex = WeightedComplex::new(
        vec!["v0".to_owned(), "v1".to_owned()],
        vec![("v0".to_owned(), "v1".to_owned())],
        vec![one],
    );
    let seminorm = complex
        .l1_quotient_presentation()
        .expect("valid 2-vertex weighted complex builds L1 quotient");
    assert_eq!(seminorm.boundary().len(), 1);
    assert_eq!(seminorm.weights().len(), 1);

    // L6 engine_state: empty published-series matrix must be refused.
    assert_eq!(
        validate_published_series_matrix_v1(&[]),
        Err(PublishedSeriesAgreementError::MatrixChanged)
    );

    // L6 omega_mub: Dita seed, Fourier landing invariants, and negative controls.
    assert_eq!(verify_mub_crate_invariants(), Ok(()));
    assert!(
        omega_mub::native::campaign::mub6_dita_seed_cover::dita_seed_triple_is_pairwise_mu(0, 8),
        "canonical Dita seed (0, 8) must satisfy pairwise mutual unbiasedness"
    );
    let cols = omega_mub::native::campaign::mub6_dita_seed_cover::dita_seed_triple_columns(0, 8);
    assert_eq!(cols.len(), 18);
    let b1 = [
        cols[0].clone(),
        cols[1].clone(),
        cols[2].clone(),
        cols[3].clone(),
        cols[4].clone(),
        cols[5].clone(),
    ];
    let b2 = [
        cols[6].clone(),
        cols[7].clone(),
        cols[8].clone(),
        cols[9].clone(),
        cols[10].clone(),
        cols[11].clone(),
    ];
    assert!(
        omega_mub::native::campaign::mub6_f6_external_b3::bases_are_mutually_unbiased(&b1, &b2),
        "distinct bases b1, b2 in Dita seed (0, 8) must be mutually unbiased"
    );
    // Negative controls: a basis is never mutually unbiased with itself, and unlocked Dita seeds are refused.
    assert!(
        !omega_mub::native::campaign::mub6_f6_external_b3::bases_are_mutually_unbiased(&b1, &b1),
        "basis b1 must not be mutually unbiased with itself"
    );
    assert!(
        omega_mub::native::campaign::mub6_dita_seed_cover::resolve_genuine_dita_qa(99, 99).is_err(),
        "non-locked Dita seed (99, 99) must be refused"
    );
}
