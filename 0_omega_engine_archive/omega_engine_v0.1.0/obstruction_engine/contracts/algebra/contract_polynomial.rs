// Contract: Truncated Polynomial Algebra — scalars/polynomial.rs
//
// Governs: TruncatedPolynomialAlgebra
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct PolynomialAlgebraContract;
impl Sealed for PolynomialAlgebraContract {}
impl AlgebraLawKind for PolynomialAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn polynomial_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_006".into(),
        name: "TruncatedPolynomialAlgebra".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("A: HigherProductAlgebra".into()),
        codomain_type: Some("A: HigherProductAlgebra".into()),
        subject_type: Some("TruncatedPolynomialAlgebra".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "truncation_bound: a.coeffs.len() <= algebra.truncation".into(),
            "differential_vanishes: m1(a) == 0".into(),
            "product_truncation: m2(a, b).coeffs.len() <= algebra.truncation".into(),
            "higher_products_vanish: m3(a, b, c) == 0".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::polynomial::{
        TruncatedPolynomial, TruncatedPolynomialAlgebra,
    };
    use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;

    #[test]
    fn contract_descriptor_validates() {
        let desc = polynomial_contract();
        desc.validate().expect("schema validation failed");
        assert_eq!(desc.subject_type.unwrap(), "TruncatedPolynomialAlgebra");
        assert_eq!(desc.laws.as_ref().unwrap().len(), 4);
    }

    #[test]
    fn semantic_law_compliance_polynomial() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let a = TruncatedPolynomial::monomial(1, 1, 4, 2);
        let b = TruncatedPolynomial::monomial(2, 2, 4, 2);
        let c = TruncatedPolynomial::monomial(3, 3, 4, 2);

        // P2: Truncation lengths
        assert!(
            a.coeffs.len() <= algebra.truncation,
            "truncation bound failed"
        );

        // P3: m1 = 0
        assert!(algebra.is_zero(&algebra.m1(&a)), "differential failed");

        // P1: Product truncation
        let prod = algebra.m2(&a, &b);
        assert!(
            prod.coeffs.len() <= algebra.truncation,
            "product truncation failed"
        );

        // P4: m3 = 0
        assert!(
            algebra.is_zero(&algebra.m3(&a, &b, &c)),
            "higher products failed"
        );
    }
}
