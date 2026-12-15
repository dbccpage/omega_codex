// # Free DSL Structural Contract
//
// Formalizes the `FreeDsl` type as a Categorical Free Monad over a Signature Functor.
//
// ## Classification: Algebra

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct FreeDslAlgebraContract;
impl Sealed for FreeDslAlgebraContract {}
impl AlgebraLawKind for FreeDslAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn free_dsl_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_DSL_001".into(),
        name: "FreeMonad".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("S: Signature".into()),
        codomain_type: Some("FreeDsl<S, A>".into()),
        subject_type: Some("FreeDsl".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "left_identity: pure(a).flat_map(f) == f(a)".into(),
            "right_identity: m.flat_map(pure) == m".into(),
            "associativity: m.flat_map(f).flat_map(g) == m.flat_map(|x| f(x).flat_map(g))".into(),
            "functor_preservation: m.map_holes(f) preserves signature structure".into(),
            "evaluation_catamorphism: cata(pure_f, alg) folds signature evaluation completely"
                .into(),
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
        let desc = free_dsl_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = free_dsl_contract();
        assert_eq!(desc.id, "ALG_DSL_001");
        assert_eq!(desc.name, "FreeMonad");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "4_CategoryTheory");
        assert_eq!(desc.subject_type.unwrap(), "FreeDsl");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 5);
        assert_eq!(laws[0], "left_identity: pure(a).flat_map(f) == f(a)");
        assert_eq!(laws[1], "right_identity: m.flat_map(pure) == m");
        assert_eq!(
            laws[2],
            "associativity: m.flat_map(f).flat_map(g) == m.flat_map(|x| f(x).flat_map(g))"
        );
        assert_eq!(
            laws[3],
            "functor_preservation: m.map_holes(f) preserves signature structure"
        );
        assert_eq!(
            laws[4],
            "evaluation_catamorphism: cata(pure_f, alg) folds signature evaluation completely"
        );
    }
}
