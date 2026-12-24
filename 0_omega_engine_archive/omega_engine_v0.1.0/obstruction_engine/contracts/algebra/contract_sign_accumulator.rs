// Contract: Sign Accumulator — scalars/sign_accumulator.rs
//
// Governs: SignAccumulator state-machine invariants.
// Kind: ValidationUnit (stateful accumulator — NOT a pure BaseType)
// Layer: 1 (Scalars)

use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

// ─── Kind marker ─────────────────────────────────────────────

pub struct SignAccumulatorContract;
impl Sealed for SignAccumulatorContract {}

// ─── Descriptor ──────────────────────────────────────────────

pub fn sign_accumulator_contract() -> ContractDescriptor {
    ContractDescriptor {
        id: "VAL_SCALAR_009".into(),
        name: "SignAccumulatorValidation".into(),
        kind: Kind::ValidationUnit,
        domain_type: Some("SignAccumulator".into()),
        codomain_type: Some("Result<(), SignAccumulatorViolation>".into()),
        subject_type: Some("SignAccumulator".into()),
        runtime_state_type: Some(
            "SignAccumulator { sign: Parity, odd_count: usize, swap_flips: usize }".into(),
        ),
        governed_layer: None,
        governed_algebra_layer: Some("1_Scalars".into()),
        decision_scope: None,
        laws: None,
        algebra_laws: Some(vec![
            "Parity consistency: current_parity() == (odd_count % 2 == 0 ? Even : Odd)".into(),
            "Sign consistency: current_sign() == parity_add(parity, swap_parity)".into(),
            "Reset identity: reset() => (Even, 0, 0)".into(),
            "Compose additivity: compose(a,b).odd_count == a.odd_count + b.odd_count".into(),
        ]),
        constraints: ConstraintBlock {
            hidden_state_forbidden: Some(false),
            search_forbidden: Some(true),
            iteration_forbidden: Some(true),
            mutation_forbidden: Some(false),
            ..Default::default()
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::sign_accumulator::SignAccumulator;
    use crate::obstruction_engine::algebra::homological::graded_element::Parity;

    #[test]
    fn contract_descriptor_validates() {
        let desc = sign_accumulator_contract();
        desc.validate().expect("schema validation failed");
    }

    #[test]
    fn contract_descriptor_integrity() {
        let desc = sign_accumulator_contract();
        assert_eq!(desc.id, "VAL_SCALAR_009");
        assert_eq!(desc.name, "SignAccumulatorValidation");
        assert_eq!(desc.kind, Kind::ValidationUnit);
    }

    #[test]
    fn semantic_law_compliance_accumulator() {
        // Validation: reset clears all fields
        let mut a = SignAccumulator::new();
        a.multiply(Parity::Odd);
        a.record_swap(Parity::Odd, Parity::Odd);
        a.reset();
        assert_eq!(a.current_sign(), Parity::Even, "reset failed to clear sign");
        assert_eq!(a.odd_count(), 0, "reset failed to clear odd_count");
        assert_eq!(a.swap_flips(), 0, "reset failed to clear swap_flips");

        // Validation: multiply(Odd) increments odd_count and sets sign based on parity
        let mut b = SignAccumulator::new();
        b.multiply(Parity::Odd);
        assert_eq!(
            b.odd_count(),
            1,
            "multiply(Odd) missing odd_count increment"
        );
        assert_eq!(b.current_sign(), Parity::Odd, "multiply(Odd) wrong sign");
        assert_eq!(
            b.current_parity(),
            Parity::Odd,
            "multiply(Odd) wrong parity"
        );

        // Second multiply(Odd) increments again to Even parity
        b.multiply(Parity::Odd);
        assert_eq!(b.odd_count(), 2, "multiply(Odd) secondary increment failed");
        assert_eq!(
            b.current_sign(),
            Parity::Even,
            "multiply(Odd) Even parity resolution failed"
        );
        assert_eq!(
            b.current_parity(),
            Parity::Even,
            "multiply(Odd) Even parity state failed"
        );

        // Validation: record_swap(Odd, Odd) flips sign and increments swap_flips
        let mut c = SignAccumulator::new();
        c.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(
            c.current_sign(),
            Parity::Odd,
            "record_swap parity flip failed"
        );
        assert_eq!(c.swap_flips(), 1, "record_swap swap_flips increment failed");

        // record_swap with Evens shouldn't flip
        c.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(
            c.current_sign(),
            Parity::Odd,
            "record_swap ignored Even case failed"
        );
        assert_eq!(
            c.swap_flips(),
            1,
            "record_swap ignored Even swap_flips failed"
        );

        // Validation: compose combines sign, odd count, and swap flips
        let mut d = SignAccumulator::new();
        d.multiply(Parity::Odd);
        d.record_swap(Parity::Odd, Parity::Odd); // d -> sign: Even, odd:1, swap:1

        let mut e = SignAccumulator::new();
        e.multiply(Parity::Odd); // e -> sign: Odd, odd:1, swap:0

        let f = d.compose(&e); // f -> sign: Even*Odd=Odd, odd:2, swap:1
        assert_eq!(f.current_sign(), Parity::Odd, "compose sign failed");
        assert_eq!(f.odd_count(), 2, "compose odd_count failed");
        assert_eq!(f.swap_flips(), 1, "compose swap_flips failed");
    }
}
