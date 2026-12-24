// Validation: Sign Accumulator state transitions â€” scalars/sign_accumulator.rs
//
// Validates operational state machine invariants for SignAccumulator.

use crate::algebra::homological::graded_element::Parity;
use crate::algebra::scalars::sign_accumulator::SignAccumulator;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum SignAccumulatorViolation {
    ResetSignNotEven,
    ResetOddCountNotZero,
    ResetSwapFlipsNotZero,
    MultiplyEvenNoOp { field: &'static str },
    MultiplyOddSignWrong { expected: Parity, got: Parity },
    MultiplyOddCountWrong { expected: usize, got: usize },
    ParityMismatch { expected: Parity, got: Parity },
    SwapOddOddDidNotFlip,
    SwapNonOddOddShouldNotFlip { i_parity: Parity, j_parity: Parity },
    ComposeOddCountWrong { expected: usize, got: usize },
    ComposeSwapFlipsWrong { expected: usize, got: usize },
    ComposeSignWrong { expected: Parity, got: Parity },
}

// â”€â”€â”€ Validator â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validates sign-accumulator state-machine invariants.
///
/// Checks:
/// 1. Parity consistency: current_parity() must agree with odd_count() mod 2.
/// 2. Sign consistency: current_sign() must equal the XOR of parity with swap parity.
pub fn validate_sign_accumulator(acc: &SignAccumulator) -> Result<(), SignAccumulatorViolation> {
    let expected_parity = match acc.odd_count().is_multiple_of(2) {
        true => Parity::Even,
        false => Parity::Odd,
    };
    (acc.current_parity() == expected_parity)
        .then_some(())
        .ok_or(SignAccumulatorViolation::ParityMismatch {
            expected: expected_parity,
            got: acc.current_parity(),
        })?;

    // Sign must reflect both multiply-parity and swap-flips.
    // If swap_flips is odd, sign is flipped relative to parity.
    let parity_from_swaps = match acc.swap_flips().is_multiple_of(2) {
        true => Parity::Even,
        false => Parity::Odd,
    };
    let expected_sign = if expected_parity == parity_from_swaps {
        Parity::Even
    } else {
        Parity::Odd
    };
    (acc.current_sign() == expected_sign).then_some(()).ok_or(
        SignAccumulatorViolation::ComposeSignWrong {
            expected: expected_sign,
            got: acc.current_sign(),
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_accumulator_is_identity() {
        let acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.odd_count(), 0);
        assert_eq!(acc.swap_flips(), 0);
    }

    #[test]
    fn reset_clears_all_state() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Odd);
        acc.record_swap(Parity::Odd, Parity::Odd);
        acc.reset();
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.odd_count(), 0);
        assert_eq!(acc.swap_flips(), 0);
    }

    #[test]
    fn multiply_even_is_noop() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Even);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.odd_count(), 0);
    }

    #[test]
    fn multiply_odd_toggles_sign() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.odd_count(), 1);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.odd_count(), 2);
    }

    #[test]
    fn current_parity_matches_odd_count() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);

        acc.multiply(Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Odd);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Even);
    }

    #[test]
    fn record_swap_odd_odd_flips() {
        let mut acc = SignAccumulator::new();
        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.swap_flips(), 1);
        assert_eq!(acc.current_sign(), Parity::Odd);
    }

    #[test]
    fn record_swap_even_even_does_not_flip() {
        let mut acc = SignAccumulator::new();
        acc.record_swap(Parity::Even, Parity::Even);
        assert_eq!(acc.swap_flips(), 0);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn record_swap_odd_even_does_not_flip() {
        let mut acc = SignAccumulator::new();
        acc.record_swap(Parity::Odd, Parity::Even);
        assert_eq!(acc.swap_flips(), 0);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn record_swap_even_odd_does_not_flip() {
        let mut acc = SignAccumulator::new();
        acc.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(acc.swap_flips(), 0);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn compose_identity_with_fresh_accumulator() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Odd);
        let fresh = SignAccumulator::new();
        let composed = acc.compose(&fresh);
        assert_eq!(composed.odd_count(), 1);
        assert_eq!(composed.swap_flips(), 0);
        assert_eq!(composed.current_sign(), Parity::Odd);
    }

    #[test]
    fn compose_adds_counts_and_multiplies_signs() {
        let mut a = SignAccumulator::new();
        a.multiply(Parity::Odd);
        a.multiply(Parity::Odd);
        a.record_swap(Parity::Odd, Parity::Odd);
        // a: odd_count=2, swap_flips=1, sign=Odd

        let mut b = SignAccumulator::new();
        b.multiply(Parity::Odd);
        // b: odd_count=1, swap_flips=0, sign=Odd

        let c = a.compose(&b);
        assert_eq!(c.odd_count(), 3);
        assert_eq!(c.swap_flips(), 1);
        // Odd * Odd = Even
        assert_eq!(c.current_sign(), Parity::Even);
    }

    #[test]
    fn compose_both_fresh_is_fresh() {
        let a = SignAccumulator::new();
        let b = SignAccumulator::new();
        let c = a.compose(&b);
        assert_eq!(c.current_sign(), Parity::Even);
        assert_eq!(c.odd_count(), 0);
        assert_eq!(c.swap_flips(), 0);
    }

    // â”€â”€ validate_sign_accumulator() tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[test]
    fn validate_fresh_accumulator_passes() {
        let acc = SignAccumulator::new();
        validate_sign_accumulator(&acc).expect("fresh accumulator must validate");
    }

    #[test]
    fn validate_after_multiply_odd() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Odd);
        validate_sign_accumulator(&acc).expect("post-multiply(Odd) must validate");
    }

    #[test]
    fn validate_after_swap_and_multiply() {
        let mut acc = SignAccumulator::new();
        acc.multiply(Parity::Odd);
        acc.record_swap(Parity::Odd, Parity::Odd);
        validate_sign_accumulator(&acc).expect("post-swap must validate");
    }

    #[test]
    fn validate_composed_accumulator() {
        let mut a = SignAccumulator::new();
        a.multiply(Parity::Odd);
        a.record_swap(Parity::Odd, Parity::Odd);
        let mut b = SignAccumulator::new();
        b.multiply(Parity::Odd);
        let c = a.compose(&b);
        validate_sign_accumulator(&c).expect("composed accumulator must validate");
    }
}
