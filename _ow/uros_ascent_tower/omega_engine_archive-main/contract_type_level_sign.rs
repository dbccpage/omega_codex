// Contract: Type-Level Sign Algebra — scalars/type_level_sign.rs
//
// Governs: SignMul trait and SignPos / SignNeg types.
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct TypeLevelSignContract;
impl Sealed for TypeLevelSignContract {}
impl AlgebraLawKind for TypeLevelSignContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn type_level_sign_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_010".into(),
        name: "TypeLevelSign".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("S: ReifySign".into()),
        codomain_type: Some("S: ReifySign".into()),
        subject_type: Some("SignMul".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "pos_identity: Pos * a == a".into(),
            "neg_involution: Neg * Neg == Pos".into(),
            "neg_pos_commute: Neg * Pos == Neg".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::type_level_sign::{
        ReifySign, RuntimeSign, SignMul, SignNeg, SignPos,
    };

    #[test]
    fn contract_descriptor_validates() {
        let desc = type_level_sign_contract();
        desc.validate().expect("schema validation failed");
        assert_eq!(desc.subject_type.unwrap(), "SignMul");
        assert_eq!(desc.laws.as_ref().unwrap().len(), 3);
    }

    #[test]
    fn semantic_law_compliance_type_level_sign() {
        // We verify the type-level mapping at runtime via ReifySign to prove compliance bounds
        let pos_pos = <<SignPos as SignMul<SignPos>>::Output as ReifySign>::VALUE;
        assert_eq!(pos_pos, RuntimeSign::Pos, "Pos * Pos != Pos");

        let neg_neg = <<SignNeg as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
        assert_eq!(neg_neg, RuntimeSign::Pos, "Neg * Neg != Pos");

        let neg_pos = <<SignNeg as SignMul<SignPos>>::Output as ReifySign>::VALUE;
        assert_eq!(neg_pos, RuntimeSign::Neg, "Neg * Pos != Neg");

        let pos_neg = <<SignPos as SignMul<SignNeg>>::Output as ReifySign>::VALUE;
        assert_eq!(pos_neg, RuntimeSign::Neg, "Pos * Neg != Neg");
    }
}
