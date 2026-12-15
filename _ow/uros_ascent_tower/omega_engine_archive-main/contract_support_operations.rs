// Contract: Support Operations — linear/support_operations.rs
//
// Governs: subset operator methods
// Kind: AlgebraLaw
// Layer: 3 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct SupportOperationsAlgebraContract;
impl Sealed for SupportOperationsAlgebraContract {}
impl AlgebraLawKind for SupportOperationsAlgebraContract {}

pub fn support_operations_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_007".into(),
        name: "SupportOperations".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("Vec<f64>".into()),
        codomain_type: Some("Vec<f64>".into()),
        subject_type: Some("Support".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "merge_commutative: merge(x,y) == merge(y,x)".into(),
            "split_recombination: merge(split_by_indices(x)) == x".into(),
            "projection_idempotence: project(project(x)) == project(x)".into(),
            "coordinate_additivity: phi(x+y) == phi(x) + phi(y)".into(),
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
        support_operations_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = support_operations_contract();
        assert_eq!(desc.id, "ALG_LIN_007");
        assert_eq!(desc.name, "SupportOperations");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 4);
    }
}
