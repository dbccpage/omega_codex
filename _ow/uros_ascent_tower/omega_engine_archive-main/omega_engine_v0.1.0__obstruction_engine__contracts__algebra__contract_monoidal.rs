// Contract: MonoidalCategory — category_theory/monoidal.rs
//
// Governs: trait MonoidalCategory + BraidedMonoidal + SymmetricMonoidal
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct MonoidalAlgebraContract;
impl Sealed for MonoidalAlgebraContract {}
impl AlgebraLawKind for MonoidalAlgebraContract {}

pub fn monoidal_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_006".into(),
        name: "MonoidalCategory".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("C: Category".into()),
        codomain_type: Some("C: Category".into()),
        subject_type: Some("MonoidalCategory".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "associator_boundary: src(α) == (A⊗B)⊗C && tgt(α) == A⊗(B⊗C)".into(),
            "left_unitor_boundary: src(λ_A) == I⊗A && tgt(λ_A) == A".into(),
            "right_unitor_boundary: src(ρ_A) == A⊗I && tgt(ρ_A) == A".into(),
            "braiding_boundary: src(σ_{A,B}) == A⊗B && tgt(σ_{A,B}) == B⊗A".into(),
            "symmetry: σ_{B,A} ∘ σ_{A,B} == id_{A⊗B}".into(),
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
        monoidal_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = monoidal_contract();
        assert_eq!(desc.id, "ALG_CAT_006");
        assert_eq!(desc.name, "MonoidalCategory");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 5);
        assert!(laws[4].starts_with("symmetry"));
    }
}
