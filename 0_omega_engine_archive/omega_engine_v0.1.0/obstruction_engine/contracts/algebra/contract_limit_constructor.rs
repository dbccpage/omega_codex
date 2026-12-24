// Contract: LimitConstructor — category_theory/limit_constructor.rs
//
// Governs: traits HasProducts + HasEqualizers + HasPullbacks
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct LimitConstructorAlgebraContract;
impl Sealed for LimitConstructorAlgebraContract {}
impl AlgebraLawKind for LimitConstructorAlgebraContract {}

pub fn limit_constructor_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_007".into(),
        name: "LimitConstructor".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("C: Category".into()),
        codomain_type: Some("C: Category".into()),
        subject_type: Some("HasProducts + HasEqualizers + HasPullbacks".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "product_projections: src(π₁) == A×B && tgt(π₁) == A && tgt(π₂) == B".into(),
            "equalizer_fork: f ∘ e == g ∘ e".into(),
            "pullback_square: f ∘ p₁ == g ∘ p₂".into(),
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
        limit_constructor_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = limit_constructor_contract();
        assert_eq!(desc.id, "ALG_CAT_007");
        assert_eq!(desc.name, "LimitConstructor");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 3);
        assert!(laws[2].starts_with("pullback_square"));
    }
}
