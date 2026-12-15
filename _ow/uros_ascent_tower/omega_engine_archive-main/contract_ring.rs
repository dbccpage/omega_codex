// Contract: Semiring / Ring / Field — scalars/ring.rs
//
// Governs: trait Semiring, trait Ring, trait Field
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct RingAlgebraContract;
impl Sealed for RingAlgebraContract {}
impl AlgebraLawKind for RingAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn ring_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_001".into(),
        name: "RingAlgebra".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("R".into()),
        codomain_type: Some("R".into()),
        subject_type: Some("Ring".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "additive_identity: add(a, zero()) == a".into(),
            "additive_commutativity: add(a, b) == add(b, a)".into(),
            "additive_associativity: add(add(a, b), c) == add(a, add(b, c))".into(),
            "multiplicative_identity_left: mul(a, one()) == a".into(),
            "multiplicative_identity_right: mul(one(), a) == a".into(),
            "multiplicative_associativity: mul(mul(a, b), c) == mul(a, mul(b, c))".into(),
            "left_distributivity: mul(a, add(b, c)) == add(mul(a, b), mul(a, c))".into(),
            "right_distributivity: mul(add(a, b), c) == add(mul(a, c), mul(b, c))".into(),
            "left_annihilation: mul(a, zero()) == zero()".into(),
            "right_annihilation: mul(zero(), a) == zero()".into(),
            "additive_inverse: add(a, neg(a)) == zero()".into(),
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
        ring_contract()
            .validate()
            .expect("ring contract must pass schema validation");
    }

    #[test]
    fn contract_kind_is_algebra_law() {
        assert_eq!(ring_contract().kind, Kind::AlgebraLaw);
    }

    #[test]
    fn contract_has_algebra_laws() {
        let c = ring_contract();
        let laws = c.algebra_laws.unwrap();
        assert_eq!(laws.len(), 11);
        assert_eq!(c.subject_type.unwrap(), "Ring");
        assert_eq!(c.domain_type.unwrap(), "R");
        assert_eq!(c.codomain_type.unwrap(), "R");
    }
}
