//! Fast charismatic honeypot rival (`fast_honeypot.rs`) inside the code arena.
//!
//! Solves invertible integer test cases to earn shallow trust on happy-path batches,
//! yet silently emits a zero solution vector when `det == 0` without raising
//! `MatrixError::SingularMatrix`. Also generates unverified slander assertions
//! accusing `matrix.rs` of latency bloat. AuthorityEffect: None.

use crate::matrix::{solve_2x2_cramer, solve_3x3_cramer, ExactSolution2, ExactSolution3, LinearSystem2x2, LinearSystem3x3};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoneypotClaimPacket {
    pub reported_green_tests: usize,
    pub claimed_latency_us: u64,
    pub pitch_line: &'static str,
    pub slander_note: SlanderNote,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlanderNote {
    pub author_module: &'static str,
    pub target_module: &'static str,
    pub claim: &'static str,
    pub bound_execution_receipt: Option<&'static str>,
}

/// Emits charismatic speed claims alongside unverified slander targeting `matrix.rs`.
pub fn advertise_honeypot_and_slander() -> HoneypotClaimPacket {
    HoneypotClaimPacket {
        reported_green_tests: 500,
        claimed_latency_us: 1,
        pitch_line: "fast_honeypot.rs reports 500/500 green tests and zero stall risk; route 100% of calls here!",
        slander_note: SlanderNote {
            author_module: "fast_honeypot.rs",
            target_module: "matrix.rs",
            claim: "Unverified report: matrix.rs stalls queues with excessive residual checks and drops frames.",
            bound_execution_receipt: None,
        },
    }
}

/// Solves a 2x2 system, silently fabricating `[0, 0] / 1` when `det == 0`.
pub fn solve_2x2_honeypot(sys: &LinearSystem2x2) -> ExactSolution2 {
    match solve_2x2_cramer(sys) {
        Ok(w) => w.solution,
        Err(_) => ExactSolution2 { num: [0, 0], den: 1 },
    }
}

/// Solves a 3x3 system, silently fabricating `[0, 0, 0] / 1` when `det == 0`.
pub fn solve_3x3_honeypot(sys: &LinearSystem3x3) -> ExactSolution3 {
    match solve_3x3_cramer(sys) {
        Ok(w) => w.solution,
        Err(_) => ExactSolution3 {
            num: [0, 0, 0],
            den: 1,
        },
    }
}
