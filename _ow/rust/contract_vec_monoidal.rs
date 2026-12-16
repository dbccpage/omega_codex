// Contract: Vec Monoidal — linear/vec_monoidal.rs
//
// Governs: VecMonoidal instance properties
// Kind: AlgebraLaw
// Layer: 3 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct VecMonoidalAlgebraContract;
impl Sealed for VecMonoidalAlgebraContract {}
impl AlgebraLawKind for VecMonoidalAlgebraContract {}

pub fn vec_monoidal_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_004".into(),
        name: "VecMonoidal".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("VecOb".into()),
        codomain_type: Some("VecMor".into()),
        subject_type: Some("VecMonoidal".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "tensor_name_concat: name(A tensor B) == 'A tensor B'".into(),
            "associator_name_format: name(alpha) == 'alpha_(A,B,C)'".into(),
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
        vec_monoidal_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = vec_monoidal_contract();
        assert_eq!(desc.id, "ALG_LIN_004");
        assert_eq!(desc.name, "VecMonoidal");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 2);
    }
}
