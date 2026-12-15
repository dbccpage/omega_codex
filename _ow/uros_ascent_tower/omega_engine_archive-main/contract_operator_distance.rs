// Contract: Operator Distance — linear/operator_distance.rs
//
// Governs: operator_distance function
// Kind: AlgebraLaw
// Layer: 3 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct OperatorDistanceAlgebraContract;
impl Sealed for OperatorDistanceAlgebraContract {}
impl AlgebraLawKind for OperatorDistanceAlgebraContract {}

pub fn operator_distance_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_006".into(),
        name: "OperatorDistance".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("(OperatorSignature, OperatorSignature)".into()),
        codomain_type: Some("f64".into()),
        subject_type: Some("Metric".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "identity_of_indiscernibles: d(x,x) == 0.0".into(),
            "symmetry: d(x,y) == d(y,x)".into(),
            "triangle_inequality: d(x,z) <= d(x,y) + d(y,z)".into(),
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
        operator_distance_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = operator_distance_contract();
        assert_eq!(desc.id, "ALG_LIN_006");
        assert_eq!(desc.name, "OperatorDistance");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 3);
    }
}
