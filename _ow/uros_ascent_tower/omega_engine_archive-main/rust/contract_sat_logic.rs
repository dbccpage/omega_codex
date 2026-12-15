// Contract: Boolean Algebra — scalars/sat_logic.rs
//
// Governs: trait BooleanAlgebra (and inherited Lattice / BoundedLattice laws)
// Kind: AlgebraLaw
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct BooleanAlgebraContract;
impl Sealed for BooleanAlgebraContract {}
impl AlgebraLawKind for BooleanAlgebraContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn boolean_algebra_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_005".into(),
        name: "BooleanAlgebra".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("L".into()),
        codomain_type: Some("L".into()),
        subject_type: Some("BooleanAlgebra".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "idempotency_meet: meet(a, a) == a".into(),
            "idempotency_join: join(a, a) == a".into(),
            "commutativity_meet: meet(a, b) == meet(b, a)".into(),
            "commutativity_join: join(a, b) == join(b, a)".into(),
            "associativity_meet: meet(a, meet(b, c)) == meet(meet(a, b), c)".into(),
            "associativity_join: join(a, join(b, c)) == join(join(a, b), c)".into(),
            "absorption_meet: meet(a, join(a, b)) == a".into(),
            "absorption_join: join(a, meet(a, b)) == a".into(),
            "identity_meet: meet(a, top) == a".into(),
            "identity_join: join(a, bottom) == a".into(),
            "annihilator_meet: meet(a, bottom) == bottom".into(),
            "annihilator_join: join(a, top) == top".into(),
            "complementation_meet: meet(a, not(a)) == bottom".into(),
            "complementation_join: join(a, not(a)) == top".into(),
            "distributivity_meet: meet(a, join(b, c)) == join(meet(a, b), meet(a, c))".into(),
            "distributivity_join: join(a, meet(b, c)) == meet(join(a, b), join(a, c))".into(),
            "de_morgan_meet: not(meet(a, b)) == join(not(a), not(b))".into(),
            "de_morgan_join: not(join(a, b)) == meet(not(a), not(b))".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::sat_logic::{
        BooleanAlgebra, BoundedLattice, Lattice,
    };

    #[test]
    fn contract_descriptor_validates() {
        let desc = boolean_algebra_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = boolean_algebra_contract();
        assert_eq!(desc.id, "ALG_SCALAR_005");
        assert_eq!(desc.name, "BooleanAlgebra");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "BooleanAlgebra");
        assert_eq!(desc.domain_type.unwrap(), "L");
        assert_eq!(desc.codomain_type.unwrap(), "L");
        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 18);
    }

    #[test]
    fn semantic_law_compliance_bool() {
        let a = true;
        let b = false;
        let c = true;

        let top = bool::top();
        let bot = bool::bottom();

        // Idempotency
        assert_eq!(a.meet(&a), a, "idempotency meet failed");
        assert_eq!(a.join(&a), a, "idempotency join failed");

        // Commutativity
        assert_eq!(a.meet(&b), b.meet(&a), "commutativity meet failed");
        assert_eq!(a.join(&b), b.join(&a), "commutativity join failed");

        // Associativity
        assert_eq!(
            a.meet(&b.meet(&c)),
            a.meet(&b).meet(&c),
            "associativity meet failed"
        );
        assert_eq!(
            a.join(&b.join(&c)),
            a.join(&b).join(&c),
            "associativity join failed"
        );

        // Absorption
        assert_eq!(a.meet(&a.join(&b)), a, "absorption meet failed");
        assert_eq!(a.join(&a.meet(&b)), a, "absorption join failed");

        // Identity
        assert_eq!(a.meet(&top), a, "identity meet failed");
        assert_eq!(a.join(&bot), a, "identity join failed");

        // Annihilator
        assert_eq!(a.meet(&bot), bot, "annihilator meet failed");
        assert_eq!(a.join(&top), top, "annihilator join failed");

        // Complementation
        assert_eq!(a.meet(&a.not()), bot, "complementation meet failed");
        assert_eq!(a.join(&a.not()), top, "complementation join failed");

        // Distributivity
        assert_eq!(
            a.meet(&b.join(&c)),
            a.meet(&b).join(&a.meet(&c)),
            "distributivity meet failed"
        );
        assert_eq!(
            a.join(&b.meet(&c)),
            a.join(&b).meet(&a.join(&c)),
            "distributivity join failed"
        );

        // De Morgan
        assert_eq!(
            a.meet(&b).not(),
            a.not().join(&b.not()),
            "de morgan meet failed"
        );
        assert_eq!(
            a.join(&b).not(),
            a.not().meet(&b.not()),
            "de morgan join failed"
        );
    }
}
