// Contract: HeytingAlgebra — category_theory/heyting.rs
//
// Governs: trait Lattice + trait HeytingAlgebra
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct HeytingAlgebraContract;
impl Sealed for HeytingAlgebraContract {}
impl AlgebraLawKind for HeytingAlgebraContract {}

pub fn heyting_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_003".into(),
        name: "HeytingAlgebra".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("H".into()),
        codomain_type: Some("H".into()),
        subject_type: Some("HeytingAlgebra".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "meet_idempotent: a ∧ a == a".into(),
            "meet_commutative: a ∧ b == b ∧ a".into(),
            "meet_associative: (a ∧ b) ∧ c == a ∧ (b ∧ c)".into(),
            "join_idempotent: a ∨ a == a".into(),
            "join_commutative: a ∨ b == b ∨ a".into(),
            "join_associative: (a ∨ b) ∨ c == a ∨ (b ∨ c)".into(),
            "absorption_1: a ∧ (a ∨ b) == a".into(),
            "absorption_2: a ∨ (a ∧ b) == a".into(),
            "top_identity: a ∧ ⊤ == a".into(),
            "bot_identity: a ∨ ⊥ == a".into(),
            "adjunction: a ∧ (a ⇒ b) ≤ b".into(),
            "self_implication: a ⇒ a == ⊤".into(),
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
        let desc = heyting_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = heyting_contract();
        assert_eq!(desc.id, "ALG_CAT_003");
        assert_eq!(desc.name, "HeytingAlgebra");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "4_CategoryTheory");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 12);
        assert!(laws[0].starts_with("meet_idempotent"));
        assert!(laws[10].starts_with("adjunction"));
        assert!(laws[11].starts_with("self_implication"));
    }
}
