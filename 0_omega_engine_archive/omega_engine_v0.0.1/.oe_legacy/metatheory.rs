
use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

const CAP_BOUND: f64 = 2.0;

pub struct ComputationalToposState {
    pub consistency: f64,
    pub availability: f64,
    pub partition_tolerance: f64,
}

pub struct ComputationalToposFunctor;

impl TopologicalObstruction for ComputationalToposFunctor {
    type DomainState = ComputationalToposState;

    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        let sum = state.consistency.max(0.0)
            + state.availability.max(0.0)
            + state.partition_tolerance.max(0.0);
        if sum <= CAP_BOUND {
            0.0
        } else {
            (sum - CAP_BOUND).max(0.0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_cap_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 0.0,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn cap_violation_produces_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.9,
            availability: 0.9,
            partition_tolerance: 0.9,
        };
        let tear = functor.evaluate_obstruction(&state);
        assert!((tear - 0.7).abs() < 1e-10);
    }

    #[test]
    fn boundary_at_exactly_two() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.8,
            availability: 0.7,
            partition_tolerance: 0.5,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn tear_magnitude_proportional_to_excess() {
        let functor = ComputationalToposFunctor;
        let small = ComputationalToposState {
            consistency: 0.8,
            availability: 0.8,
            partition_tolerance: 0.5,
        };
        let large = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 1.0,
        };
        let tear_small = functor.evaluate_obstruction(&small);
        let tear_large = functor.evaluate_obstruction(&large);
        assert!((tear_small - 0.1).abs() < 1e-10);
        assert!((tear_large - 1.0).abs() < 1e-10);
        assert!(tear_large > tear_small);
    }

    #[test]
    fn all_zeros_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.0,
            availability: 0.0,
            partition_tolerance: 0.0,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }
}
