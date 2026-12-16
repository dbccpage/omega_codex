// Contract: GaloisConnection — category_theory/galois_connection.rs
//
// Governs: trait GaloisConnection
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct GaloisConnectionAlgebraContract;
impl Sealed for GaloisConnectionAlgebraContract {}
impl AlgebraLawKind for GaloisConnectionAlgebraContract {}

pub fn galois_connection_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_CAT_005".into(),
        name: "GaloisConnection".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("L".into()),
        codomain_type: Some("R".into()),
        subject_type: Some("GaloisConnection".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "unit: l ≤ upper(lower(l))".into(),
            "counit: lower(upper(r)) ≤ r".into(),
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
        galois_connection_contract()
            .validate()
            .expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = galois_connection_contract();
        assert_eq!(desc.id, "ALG_CAT_005");
        assert_eq!(desc.name, "GaloisConnection");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 2);
        assert!(laws[0].starts_with("unit"));
        assert!(laws[1].starts_with("counit"));
    }
}
