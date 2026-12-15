// Contract: StarRing — scalars/complex.rs
//
// Governs: trait StarRing
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct StarRingAlgebraContract;
impl Sealed for StarRingAlgebraContract {}
impl AlgebraLawKind for StarRingAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn star_ring_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_002".into(),
        name: "StarRing".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("R".into()),
        codomain_type: Some("R".into()),
        subject_type: Some("StarRing".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "involution: star(star(a)) == a".into(),
            "additive_homomorphism: star(a + b) == star(a) + star(b)".into(),
            "anti_multiplicative: star(a * b) == star(b) * star(a)".into(),
            "unit_preservation: star(one) == one".into(),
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
        let desc = star_ring_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = star_ring_contract();
        assert_eq!(desc.id, "ALG_SCALAR_002");
        assert_eq!(desc.name, "StarRing");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "StarRing");
        assert_eq!(desc.domain_type.unwrap(), "R");
        assert_eq!(desc.codomain_type.unwrap(), "R");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 4);
        assert_eq!(laws[0], "involution: star(star(a)) == a");
        assert_eq!(
            laws[1],
            "additive_homomorphism: star(a + b) == star(a) + star(b)"
        );
        assert_eq!(
            laws[2],
            "anti_multiplicative: star(a * b) == star(b) * star(a)"
        );
        assert_eq!(laws[3], "unit_preservation: star(one) == one");
    }
}
