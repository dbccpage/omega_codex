// Contract: DSL Signatures — dsl/dsl_signatures.rs
//
// Governs: ArithSig, MorphismSig (and Functors implementing Signature)
// Kind: AlgebraLaw
// Layer: 4 (CategoryTheory)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct DslSignatureContract;
impl Sealed for DslSignatureContract {}
impl AlgebraLawKind for DslSignatureContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn dsl_signature_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_DSL_002".into(),
        name: "FunctorSignature".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("S: Signature".into()),
        codomain_type: Some("S: Signature".into()),
        subject_type: Some("Signature".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "functor_identity: fmap(id) == id".into(),
            "functor_composition: fmap(f . g) == fmap(f) . fmap(g)".into(),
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
        let desc = dsl_signature_contract();
        desc.validate().expect("schema validation failed");
        assert_eq!(desc.subject_type.unwrap(), "Signature");
        assert_eq!(desc.laws.as_ref().unwrap().len(), 2);
    }
}
