// Contract: GF(2) Field — scalars/gf2_arithmetic.rs
//
// Governs: Gf2 + trait CharacteristicTwo
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct Gf2AlgebraContract;
impl Sealed for Gf2AlgebraContract {}
impl AlgebraLawKind for Gf2AlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn gf2_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_004".into(),
        name: "Gf2Field".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("R".into()),
        codomain_type: Some("R".into()),
        subject_type: Some("Gf2".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "additive_identity: a + 0 == a".into(),
            "multiplicative_identity: a * 1 == a".into(),
            "additive_inverse: a + a == 0".into(),
            "char_2: add(a, a) == zero()".into(),
            "field_inverse: a != 0 implies a * inv(a) == 1".into(),
            "distributivity: a * (b + c) == a*b + a*c".into(),
            "idempotency: mul(a, a) == a".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contract_descriptor_validates() {
        let desc = gf2_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = gf2_contract();
        assert_eq!(desc.id, "ALG_SCALAR_004");
        assert_eq!(desc.name, "Gf2Field");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "Gf2");
        assert_eq!(desc.domain_type.unwrap(), "R");
        assert_eq!(desc.codomain_type.unwrap(), "R");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 7);
        assert!(laws.iter().any(|law| law.starts_with("field_inverse")));
        assert!(laws.iter().any(|law| law.starts_with("char_2")));
    }
}
