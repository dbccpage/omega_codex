// Contract: FibredCategory — category_theory/fibred_category.rs
//
// Governs: trait FibredCategory
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct FibredCategoryAlgebraContract;
impl Sealed for FibredCategoryAlgebraContract {}
impl AlgebraLawKind for FibredCategoryAlgebraContract {}

pub fn fibred_category_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_008".into(),
        name: "FibredCategory".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("E: Category".into()),
        codomain_type: Some("B: Category".into()),
        subject_type: Some("FibredCategory".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "projection_functoriality: p(id_e) == id_{p(e)}".into(),
            "lift_existence: p(y) == tgt(f) ⇒ ∃ f̃ with p(f̃) == f".into(),
            "lift_projection: p(cartesian_lift(f, y)) == f".into(),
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
        fibred_category_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = fibred_category_contract();
        assert_eq!(desc.id, "ALG_CAT_008");
        assert_eq!(desc.name, "FibredCategory");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 3);
        assert!(laws[0].starts_with("projection_functoriality"));
    }
}
