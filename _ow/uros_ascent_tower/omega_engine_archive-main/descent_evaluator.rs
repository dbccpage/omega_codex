use super::evaluation_result::{DescentReason, EvaluationDecision};

#[derive(Debug, Clone, Copy)]
pub struct ObstructionCoordinates {
    pub phi_1: f64,
    pub gamma_2: f64,
    pub r_cl: f64,
    pub xi: f64,
    pub phi_1_solver: f64,
}

pub struct DescentConfig {
    pub eps: f64,
    pub r_cl_max: f64,
}

impl Default for DescentConfig {
    fn default() -> Self {
        Self {
            eps: 1e-9,
            r_cl_max: 1.0,
        }
    }
}

pub struct DescentEvaluator;

impl DescentEvaluator {
    pub fn accept(
        previous: ObstructionCoordinates,
        candidate: ObstructionCoordinates,
        config: &DescentConfig,
    ) -> (EvaluationDecision, DescentReason) {
        if !candidate.phi_1.is_finite()
            || !candidate.gamma_2.is_finite()
            || !candidate.r_cl.is_finite()
            || !candidate.xi.is_finite()
            || !previous.phi_1.is_finite()
            || !previous.gamma_2.is_finite()
            || !previous.r_cl.is_finite()
            || !previous.xi.is_finite()
            || !candidate.phi_1_solver.is_finite()
            || !previous.phi_1_solver.is_finite()
        {
            return (EvaluationDecision::Reject, DescentReason::RejectedNonFinite);
        }

        let eps = config.eps;

        // Rule 0: Grounding check — heuristic Phi1 must match exact solver Phi1
        if (candidate.phi_1 - candidate.phi_1_solver).abs() > eps
            || (previous.phi_1 - previous.phi_1_solver).abs() > eps
        {
            return (
                EvaluationDecision::Reject,
                DescentReason::RejectedSolverMismatch,
            );
        }

        // Rule 3: R_cl must gate all acceptance
        if candidate.r_cl > config.r_cl_max + eps {
            return (
                EvaluationDecision::Reject,
                DescentReason::RejectedClosureRatioExceeded,
            );
        }

        // 1. Phi1 strictly decreases AND R_cl <= R_cl_max (already gated)
        if candidate.phi_1 < previous.phi_1 - eps {
            return (
                EvaluationDecision::Accept,
                DescentReason::Phi1StrictDescentGuarded,
            );
        }

        // 2. Phi1 unchanged AND Gamma2 strictly decreases
        if (candidate.phi_1 - previous.phi_1).abs() <= eps {
            if candidate.gamma_2 < previous.gamma_2 - eps {
                return (EvaluationDecision::Accept, DescentReason::Gamma2TieBreak);
            }

            // 3. Phi1 unchanged AND Gamma2 unchanged AND Xi strictly decreases
            if (candidate.gamma_2 - previous.gamma_2).abs() <= eps {
                if candidate.xi < previous.xi - eps {
                    return (EvaluationDecision::Accept, DescentReason::XiTieBreak);
                }
            }
        }

        (EvaluationDecision::Reject, DescentReason::RejectedNoDescent)
    }
}
