// Contract: Linear Module — linear/module.rs
//
// Governs: trait Module + VectorSpace + InnerProductSpace
// Kind: AlgebraLaw
// Layer: 2 (LinearAlgebra)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct ModuleAlgebraContract;
impl Sealed for ModuleAlgebraContract {}
impl AlgebraLawKind for ModuleAlgebraContract {}

pub fn module_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_LIN_001".into(),
        name: "LinearModule".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("M: Module".into()),
        codomain_type: Some("M: Module".into()),
        subject_type: Some("Module".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "zero_identity: a + 0 == a".into(),
            "additive_inverse: a + (-a) == 0".into(),
            "additive_associativity: (a + b) + c == a + (b + c)".into(),
            "additive_commutativity: a + b == b + a".into(),
            "scalar_identity: 1 * a == a".into(),
            "scalar_zero_annihilation: 0 * a == 0".into(),
            "scale_distributivity: (a + b) * r == a * r + b * r".into(),
            "ring_distributivity: (r + s) * a == r * a + s * a".into(),
            "scalar_associativity: (r * s) * a == r * (s * a)".into(),
            "ip_linearity: <a*x + y, z> == a*<x,z> + <y,z>".into(),
            "ip_symmetry: <x,y> == conj(<y,x>)".into(),
            "ip_positive_definiteness: <x,x> >= 0".into(),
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
        module_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = module_contract();
        assert_eq!(desc.id, "ALG_LIN_001");
        assert_eq!(desc.name, "LinearModule");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 12);
        assert!(laws
            .iter()
            .any(|law| law.starts_with("scalar_associativity")));
        assert!(laws
            .iter()
            .any(|law| law.starts_with("ring_distributivity")));
    }
}
