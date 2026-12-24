/// ThresholdReducer = numerical sparsification reducer
/// NOT a canonical Φ₁ projector
/// NOT an h₁ authority
///
/// Algebraic role:
///   T_ε : C¹ → C¹
///   (T_εδ)_e = 0 if |δ_e| ≤ ε else δ_e
///
/// Properties:
///   idempotent
///   support-nonincreasing
///   ||T_εδ||₁ ≤ ||δ||₁
///
/// Use only after certification:
///   solve_l1_hodge → h₁ → optional ThresholdReducer for support cleanup

use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::failure_operator::OperatorFailure;
use crate::obstruction_engine::kernel::operator_trait::OperatorTrait;
use crate::obstruction_engine::operators::reducers::reducer::Reducer;
use crate::obstruction_engine::types::Obstruction;

pub struct ThresholdReducer {
    pub threshold: f64,
}

impl ThresholdReducer {
    pub fn try_new(threshold: f64) -> Result<Self, ReducerFailure> {
        if !threshold.is_finite() {
            return Err(ReducerFailure::ReductionUndefined {
                reason: "Invalid bounds",
            });
        }

        Ok(Self {
            threshold: threshold.abs(),
        })
    }

    pub fn new(threshold: f64) -> Self {
        Self::try_new(threshold).expect("invalid threshold")
    }
}

impl OperatorTrait for ThresholdReducer {
    fn apply(&self, obstruction: Obstruction) -> Result<Obstruction, OperatorFailure> {
        let delta: Vec<f64> = obstruction
            .delta()
            .iter()
            .map(|value| {
                if value.abs() <= self.threshold {
                    0.0
                } else {
                    *value
                }
            })
            .collect();

        obstruction
            .with_delta(delta)
            .map_err(|err| OperatorFailure::InvariantViolation(err.to_string()))
    }
}

impl Reducer for ThresholdReducer {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threshold_is_idempotent() {
        let r = ThresholdReducer::new(0.1);
        let obs = Obstruction::new(vec![0.05, 0.15, -0.05, -0.2]).unwrap();
        
        let once = r.apply(obs).unwrap();
        let twice = r.apply(once.clone()).unwrap();
        assert_eq!(once.delta(), twice.delta());
        assert_eq!(twice.delta(), &[0.0, 0.15, 0.0, -0.2]);
    }

    #[test]
    fn test_nan_rejection() {
        assert!(ThresholdReducer::try_new(f64::NAN).is_err());
        assert!(ThresholdReducer::try_new(f64::INFINITY).is_err());
    }
}
