// Contract: Category — category_theory/category.rs
//
// Governs: trait Category
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct CategoryAlgebraContract;
impl Sealed for CategoryAlgebraContract {}
impl AlgebraLawKind for CategoryAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn category_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_001".into(),
        name: "Category".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("Mor".into()),
        codomain_type: Some("Mor".into()),
        subject_type: Some("Category".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "left_identity: compose(id(src(f)), f) == f".into(),
            "right_identity: compose(f, id(tgt(f))) == f".into(),
            "associativity: compose(compose(f, g), h) == compose(f, compose(g, h))".into(),
            "id_boundaries: src(id(x)) == x && tgt(id(x)) == x".into(),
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
        let desc = category_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = category_contract();
        assert_eq!(desc.id, "ALG_CAT_001");
        assert_eq!(desc.name, "Category");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "4_CategoryTheory");
        assert_eq!(desc.subject_type.unwrap(), "Category");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 4);
        assert!(laws[0].starts_with("left_identity"));
        assert!(laws[1].starts_with("right_identity"));
        assert!(laws[2].starts_with("associativity"));
        assert!(laws[3].starts_with("id_boundaries"));
    }
}
