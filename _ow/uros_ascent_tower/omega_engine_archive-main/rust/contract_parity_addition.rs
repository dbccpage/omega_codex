use crate::obstruction_engine::contracts::base_contracts::kinds::AlgebraLawKind;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub struct ParityAdditionAlgebraContract;
impl Sealed for ParityAdditionAlgebraContract {}
impl AlgebraLawKind for ParityAdditionAlgebraContract {}

pub fn parity_addition_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "ALG_SCALAR_007".into(),
        name: "ParityAddition".into(),
        kind: Kind::AlgebraLaw,
        domain_type: Some("P".into()),
        codomain_type: Some("P".into()),
        subject_type: Some("parity_add".into()),
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "self_cancellation: parity_add(a, a) == Even".into(),
            "commutativity: parity_add(a, b) == parity_add(b, a)".into(),
            "associativity: parity_add(parity_add(a, b), c) == parity_add(a, parity_add(b, c))"
                .into(),
            "identity: parity_add(Even, a) == a".into(),
        ]),
        governed_algebra_layer: Some("1_Scalars".into()),
        constraints: ConstraintBlock::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::parity::parity_add;
    use crate::obstruction_engine::algebra::homological::graded_element::Parity;

    #[test]
    fn contract_descriptor_integrity() {
        let desc = parity_addition_contract();
        assert_eq!(desc.id, "ALG_SCALAR_007");
        assert_eq!(desc.name, "ParityAddition");
        assert_eq!(desc.governed_algebra_layer.unwrap(), "1_Scalars");
        assert_eq!(desc.subject_type.unwrap(), "parity_add");
        assert_eq!(desc.domain_type.unwrap(), "P");
        assert_eq!(desc.codomain_type.unwrap(), "P");

        let laws = desc.algebra_laws.unwrap();
        assert_eq!(laws.len(), 4);
        assert_eq!(laws[0], "self_cancellation: parity_add(a, a) == Even");
        assert_eq!(
            laws[1],
            "commutativity: parity_add(a, b) == parity_add(b, a)"
        );
        assert_eq!(
            laws[2],
            "associativity: parity_add(parity_add(a, b), c) == parity_add(a, parity_add(b, c))"
        );
        assert_eq!(laws[3], "identity: parity_add(Even, a) == a");
    }

    #[test]
    fn semantic_law_compliance_parity_addition() {
        let even = Parity::Even;
        let odd = Parity::Odd;

        // Identity
        assert_eq!(parity_add(even, even), even, "identity failed for even");
        assert_eq!(parity_add(even, odd), odd, "identity failed for odd");

        // Self-cancellation
        assert_eq!(
            parity_add(even, even),
            even,
            "self-cancellation failed for even"
        );
        assert_eq!(
            parity_add(odd, odd),
            even,
            "self-cancellation failed for odd"
        );

        // Commutativity
        assert_eq!(
            parity_add(even, odd),
            parity_add(odd, even),
            "commutativity failed"
        );
        assert_eq!(parity_add(even, odd), odd);
        assert_eq!(parity_add(odd, even), odd);

        // Associativity
        assert_eq!(
            parity_add(parity_add(even, odd), odd),
            parity_add(even, parity_add(odd, odd)),
            "associativity failed"
        );
    }
}
