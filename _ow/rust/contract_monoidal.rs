// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__algebra__contract_monoidal.rs bytes=2220 sha256=539d005d2953cb89c84e4507e8cfef20964c646080af61f5476bf7671da0f59e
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__algebra__contract_monoidal.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__types__contract_monoidal.rs bytes=1044 sha256=d591cd7e9e09a7e28e5143ea35395562e817e2259c7a8e055e9c148900ace79a
use std::fmt::Debug;
use std::hash::Hash;

pub trait MonoidalCategory {
    type Ob: Clone + Debug + PartialEq + Eq + Hash;
    type Mor: Clone + Debug + PartialEq + Eq;

    fn tensor_ob(&self, left: &Self::Ob, right: &Self::Ob) -> Self::Ob;
    fn tensor_mor(&self, left: &Self::Mor, right: &Self::Mor) -> Self::Mor;
    fn unit(&self) -> Self::Ob;
    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;
    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;
    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;
    fn identity(&self, a: &Self::Ob) -> Self::Mor;
    fn compose(&self, first: &Self::Mor, second: &Self::Mor) -> Option<Self::Mor>;
    fn source(&self, morphism: &Self::Mor) -> Self::Ob;
    fn target(&self, morphism: &Self::Mor) -> Self::Ob;
    fn mor_eq(&self, left: &Self::Mor, right: &Self::Mor) -> bool;
}

pub trait BraidedMonoidal: MonoidalCategory {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

pub trait SymmetricMonoidal: BraidedMonoidal {}
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__types__contract_monoidal.rs
