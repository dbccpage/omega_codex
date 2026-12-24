//! Canonical descent evaluator.
//!
//! This is the ONLY candidate acceptance law.
//!
//! The law is:
//!   Phi1 decreases OR (Phi1 unchanged AND Xi decreases)
#[derive(Debug, Clone)]
pub struct DescentInput {
    pub phi1_before: f64,
    pub phi1_after: f64,
    pub xi_before: f64,
    pub xi_after: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescentReason {
    Phi1StrictDescent,
    XiTieBreak,
    RejectedNoDescent,
    RejectedNonFinite,
}

#[derive(Debug, Clone)]
pub struct DescentVerdict {
    pub accepted: bool,
    pub reason: DescentReason,
}

pub fn evaluate_candidate_step(input: &DescentInput) -> DescentVerdict {
    let finite = input.phi1_before.is_finite()
        && input.phi1_after.is_finite()
        && input.xi_before.is_finite()
        && input.xi_after.is_finite();

    if !finite {
        return DescentVerdict {
            accepted: false,
            reason: DescentReason::RejectedNonFinite,
        };
    }

    if input.phi1_after < input.phi1_before {
        return DescentVerdict {
            accepted: true,
            reason: DescentReason::Phi1StrictDescent,
        };
    }

    if input.phi1_after == input.phi1_before && input.xi_after < input.xi_before {
        return DescentVerdict {
            accepted: true,
            reason: DescentReason::XiTieBreak,
        };
    }

    DescentVerdict {
        accepted: false,
        reason: DescentReason::RejectedNoDescent,
    }
}
