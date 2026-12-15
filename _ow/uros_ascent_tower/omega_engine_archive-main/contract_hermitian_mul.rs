// Contract: Hermitian Multiplication — linear/hermitian_mul.rs
//
// Governs: Hermitian matrix kernels
// Kind: AlgebraLaw
// Layer: 3 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct HermitianMulAlgebraContract;
impl Sealed for HermitianMulAlgebraContract {}
impl AlgebraLawKind for HermitianMulAlgebraContract {}

pub fn hermitian_mul_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_003".into(),
        name: "HermitianMultiplication".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("C64".into()),
        codomain_type: Some("C64".into()),
        subject_type: Some("HermitianMatrix".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "hermitian_symmetry: c[i,j] == conj(c[j,i])".into(),
            "dimensional_consistency: c.len() == n * n".into(),
        ]),
        governed_algebra_layer: Some("3_LinearAlgebra".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_descriptor_validates() {
        hermitian_mul_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = hermitian_mul_contract();
        assert_eq!(desc.id, "ALG_LIN_003");
        assert_eq!(desc.name, "HermitianMultiplication");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 2);
    }
}
