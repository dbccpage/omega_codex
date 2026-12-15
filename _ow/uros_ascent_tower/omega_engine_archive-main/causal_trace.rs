// # Causal Trace Stage Kinds
//
// Typed stages for the autopoietic causal loop.
// Enforces ordering: InternalDescent → Exhaustion → LiftApplied → PostLiftDescent
//
// Ref: Lift Operator Spec v1.2

use serde::{Deserialize, Serialize};

/// The four causal phases of the autopoietic loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CausalStageKind {
    /// OP applied, Φ decreasing.
    InternalDescent,
    /// No further internal descent: Φ > 0 ∧ ¬∃ internal: Φ↓
    Exhaustion,
    /// Structural lift applied: G(E,V) < G(E',V')
    LiftApplied,
    /// Post-lift descent: F1 < F0
    PostLiftDescent,
}

/// Validate that a trace of causal stages follows correct ordering.
///
/// Valid sequences:
/// - [InternalDescent, Exhaustion, LiftApplied, PostLiftDescent, ...]
/// - [InternalDescent, PostLiftDescent] (resolved internally, no exhaustion)
///
/// Rules:
/// - Exhaustion must follow InternalDescent
/// - LiftApplied must follow Exhaustion
/// - PostLiftDescent must follow LiftApplied
/// - After PostLiftDescent, the loop may restart with InternalDescent
pub fn is_allowed_successor(prev: CausalStageKind, curr: CausalStageKind) -> bool {
    match curr {
        CausalStageKind::InternalDescent => {
            prev == CausalStageKind::PostLiftDescent || prev == CausalStageKind::InternalDescent
        }
        CausalStageKind::Exhaustion => prev == CausalStageKind::InternalDescent,
        CausalStageKind::LiftApplied => prev == CausalStageKind::Exhaustion,
        CausalStageKind::PostLiftDescent => prev == CausalStageKind::LiftApplied,
    }
}

pub fn validate_causal_trace(trace: &[CausalStageKind]) -> Result<(), String> {
    if trace.is_empty() {
        return Ok(());
    }

    for i in 1..trace.len() {
        let prev = trace[i - 1];
        let curr = trace[i];

        if !is_allowed_successor(prev, curr) {
            return Err(format!(
                "Invalid causal trace at position {i}: {:?} → {:?}",
                prev, curr
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use CausalStageKind::*;

    #[test]
    fn valid_full_loop() {
        let trace = vec![InternalDescent, Exhaustion, LiftApplied, PostLiftDescent];
        assert!(validate_causal_trace(&trace).is_ok());
    }

    #[test]
    fn valid_double_loop() {
        let trace = vec![
            InternalDescent,
            Exhaustion,
            LiftApplied,
            PostLiftDescent,
            InternalDescent,
            Exhaustion,
            LiftApplied,
            PostLiftDescent,
        ];
        assert!(validate_causal_trace(&trace).is_ok());
    }

    #[test]
    fn invalid_lift_before_exhaustion() {
        let trace = vec![InternalDescent, LiftApplied];
        assert!(validate_causal_trace(&trace).is_err());
    }

    #[test]
    fn invalid_descent_after_exhaustion() {
        let trace = vec![InternalDescent, Exhaustion, PostLiftDescent];
        assert!(validate_causal_trace(&trace).is_err());
    }
}
