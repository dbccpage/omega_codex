// Contract: Group — scalars/group.rs
//
// Governs: trait Group
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct GroupAlgebraContract;
impl Sealed for GroupAlgebraContract {}
impl AlgebraLawKind for GroupAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn group_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_003".into(),
        name: "Group".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("G".into()),
        codomain_type: Some("G".into()),
        subject_type: Some("Group".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "closure: op(a, b) in G".into(),
            "right_identity: op(a, identity()) == a".into(),
            "left_identity: op(identity(), a) == a".into(),
            "associativity: op(op(a, b), c) == op(a, op(b, c))".into(),
            "right_inverse: op(a, inv(a)) == identity()".into(),
            "left_inverse: op(inv(a), a) == identity()".into(),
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
        let desc = group_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = group_contract();
        assert_eq!(desc.id, "ALG_SCALAR_003");
        assert_eq!(desc.name, "Group");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "Group");
        assert_eq!(desc.domain_type.unwrap(), "G");
        assert_eq!(desc.codomain_type.unwrap(), "G");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 6);
        assert_eq!(laws[0], "closure: op(a, b) in G");
        assert_eq!(laws[1], "right_identity: op(a, identity()) == a");
        assert_eq!(laws[2], "left_identity: op(identity(), a) == a");
        assert_eq!(laws[3], "associativity: op(op(a, b), c) == op(a, op(b, c))");
        assert_eq!(laws[4], "right_inverse: op(a, inv(a)) == identity()");
        assert_eq!(laws[5], "left_inverse: op(inv(a), a) == identity()");
    }
}
