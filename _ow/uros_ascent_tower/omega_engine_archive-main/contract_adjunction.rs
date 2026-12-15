// Contract: Adjunction — category_theory/adjunction.rs
//
// Governs: trait Adjunction
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct AdjunctionAlgebraContract;
impl Sealed for AdjunctionAlgebraContract {}
impl AlgebraLawKind for AdjunctionAlgebraContract {}

pub fn adjunction_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_002".into(),
        name: "Adjunction".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("C".into()),
        codomain_type: Some("D".into()),
        subject_type: Some("Adjunction".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "unit_boundary: src(η_A) == A && tgt(η_A) == R(L(A))".into(),
            "counit_boundary: src(ε_B) == L(R(B)) && tgt(ε_B) == B".into(),
            "triangle_1: ε_{L(A)} ∘ L(η_A) == id_{L(A)}".into(),
            "triangle_2: R(ε_B) ∘ η_{R(B)} == id_{R(B)}".into(),
        ]),
        governed_algebra_layer: Some("4_CategoryTheory".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_descriptor_validates() {
        let desc = adjunction_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = adjunction_contract();
        assert_eq!(desc.id, "ALG_CAT_002");
        assert_eq!(desc.name, "Adjunction");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "4_CategoryTheory");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 4);
        assert!(laws[0].starts_with("unit_boundary"));
        assert!(laws[2].starts_with("triangle_1"));
    }
}
