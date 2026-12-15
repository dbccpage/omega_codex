//! Sign trace adapter.
//!
//! Pure representation translation from algebraic accumulator state into a
//! sign-trace DTO.
//! MUST NOT rank, reward, or decide candidate acceptance.

use crate::obstruction_engine::algebra::scalars::sign_accumulator::SignAccumulator;
use crate::obstruction_engine::observables::sign_trace::{SignSnapshot, SignTraceData};

/// Adapter: converts SignAccumulator state into a SignTraceData DTO.
///
/// This is conversion/builder logic, not a type definition.
/// Lives in adapters/ because it bridges algebra state → types.
pub fn trace_from_accumulator(acc: &SignAccumulator, rounds: Vec<SignSnapshot>) -> SignTraceData {
    SignTraceData {
        accumulated_sign: acc.current_sign(),
        odd_morphism_count: acc.odd_count(),
        koszul_flips: acc.swap_flips(),
        round_signs: rounds,
    }
}
