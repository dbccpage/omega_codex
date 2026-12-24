// Contract: Stable Norm — linear/norm.rs
//
// Governs: stable_norm operations
// Kind: AlgebraLaw
// Layer: 2 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct NormAlgebraContract;
impl Sealed for NormAlgebraContract {}
impl AlgebraLawKind for NormAlgebraContract {}

pub fn norm_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_002".into(),
        name: "StableNorm".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("CochainVector".into()),
        codomain_type: Some("StableNormResult".into()),
        subject_type: Some("Norm".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "norm_non_negative: stable_norm >= 0".into(),
            "norm_zero_iff_zero: norm(x) == 0 iff x == 0".into(),
            "gf2_homogeneity: norm(0*x) == 0 and norm(1*x) == norm(x)".into(),
            "triangle_inequality: norm(x + y) <= norm(x) + norm(y)".into(),
            "norm_minimal: stable_norm == min_weight_rep.weight()".into(),
        ]),
        governed_algebra_layer: Some("2_LinearAlgebra".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_descriptor_validates() {
        norm_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = norm_contract();
        assert_eq!(desc.id, "ALG_LIN_002");
        assert_eq!(desc.name, "StableNorm");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 5);
        assert!(laws
            .iter()
            .any(|law| law.starts_with("triangle_inequality")));
    }
}
