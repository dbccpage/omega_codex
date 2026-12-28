//! L7 Contract Conformance & Falsification Tests for `engine_homology` (`DEV-03`).
//!
//! Relocated from `engine_homology` (`cochain_complex.rs`) to break the L3b -> L2
//! dev-dependency cycle while preserving `CochainComplex` <-> `CochainComplexContract`
//! conformance checks.
//!
//! AuthorityEffect: None.

use engine_contracts::binding::{audit_contract_type_bindings, ImplementsContract};
use engine_contracts::contract_images::CochainComplexContract;
use engine_contracts::kinds::ContractEffect;
use engine_homology::cochain_complex::{CochainComplex, TheoremProvenance};
use engine_homology::errors::HomologicalError;
use engine_homology::scalar::{q, Q};
use linear_algebra::backend::basic_matrix::BasicMatrix;

/// Local L7 witness wrapper around `CochainComplex` so `ImplementsContract<CochainComplexContract>`
/// can be verified without violating Rust's orphan rule (`E0117`) or introducing an L2 -> L3
/// upward dependency in `engine_contracts`.
struct CochainComplexContractWitness(CochainComplex);

impl ImplementsContract<CochainComplexContract> for CochainComplexContractWitness {}

fn provenance(label: &str) -> TheoremProvenance {
    TheoremProvenance::new(label.to_string()).expect("non-empty test provenance should construct")
}

#[test]
fn cochain_complex_contract_type_bindings_and_witness_audit_pass() {
    let descriptor = audit_contract_type_bindings::<CochainComplexContract>()
        .expect("CochainComplexContract type bindings must audit cleanly");
    assert_eq!(descriptor.id(), "urn:omega:math:cochain_complex:v1.0.0");
    assert_eq!(descriptor.authority_effect(), ContractEffect::None);

    engine_contracts::assert_contract_binding!(
        CochainComplexContractWitness,
        CochainComplexContract
    );

    let d0 = BasicMatrix::from_row_major(2, 1, vec![q(1), q(-1)]).expect("2x1 d0");
    let d1 = BasicMatrix::from_row_major(1, 2, vec![q(1), q(1)]).expect("1x2 d1");
    let complex = CochainComplex::new(1, 2, 1, d0, d1, provenance("l7_witness_check"))
        .expect("valid d1 * d0 = 0 complex must construct");
    let witness = CochainComplexContractWitness(complex);
    assert_eq!(witness.0.dim(0), Ok(1));
    assert_eq!(witness.0.dim(1), Ok(2));
    assert_eq!(witness.0.dim(2), Ok(1));
}

#[test]
fn cochain_complex_accepts_valid_coboundary_law_and_is_deterministic() {
    let build = || {
        let d0 = BasicMatrix::from_row_major(2, 1, vec![q(2), q(-2)]).expect("2x1 d0");
        let d1 = BasicMatrix::from_row_major(1, 2, vec![q(1), q(1)]).expect("1x2 d1");
        CochainComplex::new(1, 2, 1, d0, d1, provenance("cochain_contract_positive"))
    };

    let c1 = build().expect("d1 * d0 = 0 complex must succeed");
    let c2 = build().expect("identical complex must succeed deterministically");

    assert_eq!(c1.complex_hash(), c2.complex_hash());
    assert_eq!(c1.dim(0), Ok(1));
    assert_eq!(c1.dim(1), Ok(2));
    assert_eq!(c1.dim(2), Ok(1));
}

#[test]
fn cochain_complex_rejects_nonzero_coboundary_composition() {
    // d1 * d0 = [1, 1] * [1; 1] = [2] != 0
    let d0 = BasicMatrix::from_row_major(2, 1, vec![q(1), q(1)]).expect("2x1 d0");
    let d1 = BasicMatrix::from_row_major(1, 2, vec![q(1), q(1)]).expect("1x2 d1");

    let res = CochainComplex::new(1, 2, 1, d0, d1, provenance("cochain_contract_neg_d2"));
    assert!(matches!(
        res,
        Err(HomologicalError::CoboundaryLawViolation { degree: 0 })
    ));
}

#[test]
fn cochain_complex_rejects_dimension_mismatches_and_invalid_degrees() {
    let bad_d0 = BasicMatrix::from_row_major(3, 1, vec![q(0); 3]).expect("3x1 d0");
    let ok_d1 = BasicMatrix::from_row_major(1, 2, vec![q(0); 2]).expect("1x2 d1");
    assert!(matches!(
        CochainComplex::new(1, 2, 1, bad_d0, ok_d1, provenance("bad_d0_dims")),
        Err(HomologicalError::DimensionMismatch {
            expected: 2,
            got: 3
        })
    ));

    let ok_d0 = BasicMatrix::from_row_major(2, 1, vec![q(0); 2]).expect("2x1 d0");
    let bad_d1 = BasicMatrix::from_row_major(2, 2, vec![q(0); 4]).expect("2x2 d1");
    assert!(matches!(
        CochainComplex::new(1, 2, 1, ok_d0.clone(), bad_d1, provenance("bad_d1_dims")),
        Err(HomologicalError::DimensionMismatch {
            expected: 2,
            got: 4
        })
    ));

    let valid_d1 = BasicMatrix::from_row_major(1, 2, vec![q(0); 2]).expect("1x2 d1");
    let complex = CochainComplex::new(1, 2, 1, ok_d0, valid_d1, provenance("degree_check"))
        .expect("zero maps satisfy d1 * d0 = 0");
    assert!(matches!(
        complex.dim(3),
        Err(HomologicalError::InvalidDegree(3))
    ));
    assert!(matches!(
        TheoremProvenance::new("   ".to_string()),
        Err(HomologicalError::EmptyVerificationSource)
    ));
}

#[test]
fn cochain_complex_supports_exact_non_integer_rationals() {
    let half = Q::new(1.into(), 2.into());
    let neg_half = -half.clone();
    // d0 = [1/2; -1/2], d1 = [1, 1] -> d1 * d0 = 0
    let d0 = BasicMatrix::from_row_major(2, 1, vec![half, neg_half]).expect("2x1 rational d0");
    let d1 = BasicMatrix::from_row_major(1, 2, vec![q(1), q(1)]).expect("1x2 d1");
    let complex = CochainComplex::new(1, 2, 1, d0, d1, provenance("rational_d2"))
        .expect("exact rational d1 * d0 = 0 must succeed");
    assert_eq!(complex.dim(1), Ok(2));
}
