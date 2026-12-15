// Contract: Frame — category_theory/frame.rs
//
// Governs: trait Frame (complete Heyting algebra)
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct FrameAlgebraContract;
impl Sealed for FrameAlgebraContract {}
impl AlgebraLawKind for FrameAlgebraContract {}

pub fn frame_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_004".into(),
        name: "Frame".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("H: HeytingAlgebra".into()),
        codomain_type: Some("H: HeytingAlgebra".into()),
        subject_type: Some("Frame".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "arb_join_empty: ⋁{} == ⊥".into(),
            "arb_join_singleton: ⋁{a} == a".into(),
            "meet_distributes_join: a ∧ ⋁S == ⋁{ a ∧ s | s ∈ S }".into(),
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
        frame_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = frame_contract();
        assert_eq!(desc.id, "ALG_CAT_004");
        assert_eq!(desc.name, "Frame");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 3);
        assert!(laws[2].starts_with("meet_distributes_join"));
    }
}
