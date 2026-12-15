/// The ONLY two outcomes possible from the evaluator.
/// Nothing else is representable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvaluationDecision {
    Accept,
    Reject,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescentReason {
    Phi1StrictDescentGuarded,
    Gamma2TieBreak,
    XiTieBreak,
    RejectedNoDescent,
    RejectedNonFinite,
    RejectedClosureRatioExceeded,
    RejectedSolverMismatch,
}

/// Complete evaluation trace: the before/after coordinates
/// that produced the decision.
///
/// This struct is the ONLY output of the evaluator.
/// It contains no scores, no fitness, no ranking information.
#[derive(Debug, Clone)]
pub struct EvaluationResult {
    pub decision: EvaluationDecision,
    pub phi_before: f64,
    pub phi_after: f64,
    pub gamma_before: f64,
    pub gamma_after: f64,
    pub r_cl_before: f64,
    pub r_cl_after: f64,
    pub xi_before: f64,
    pub xi_after: f64,
    pub reason: DescentReason,
}
