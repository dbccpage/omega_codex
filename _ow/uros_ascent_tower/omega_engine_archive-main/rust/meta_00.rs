use crate::obstruction_engine::functionals::phi1::raw_l1 as phi;
use crate::obstruction_engine::meta::meta_00_greedy_phi_selector::Meta00GreedyPhiSelector;
use crate::obstruction_engine::types::meta_00_selection::{Meta00Selection, Meta00SelectionError};
use crate::obstruction_engine::types::obstruction::Obstruction;

fn support_size(obs: &Obstruction, eps: f64) -> usize {
    obs.delta().iter().filter(|&&x| x.abs() > eps).count()
}
const SUPPORT_EPS: f64 = 1e-12;
const SCORE_EPS: f64 = 1e-10;

/// Exact categorization of operator types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatorKind {
    Lambda,
    Reducer,
    Transform,
}

/// Typed failure for operator application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperatorFailure {
    ComputationFailed,
    DomainMismatch,
}

pub trait Operator {
    fn kind(&self) -> OperatorKind;
    fn apply(&self, obs: Obstruction) -> Result<Obstruction, OperatorFailure>;
}

#[derive(Debug, Clone, PartialEq)]
pub enum Meta00Error {
    NonFiniteThreshold(f64),
    NonFinitePhiBefore(f64),
    NonFinitePhiAfter { index: usize, value: f64 },
    SelectionConstructorFailed(Meta00SelectionError),
}

impl Meta00GreedyPhiSelector {
    pub fn select(
        &self,
        obstruction: &Obstruction,
        operators: &[Box<dyn Operator>],
    ) -> Result<Option<Meta00Selection>, Meta00Error> {
        if !self.threshold.is_finite() {
            return Err(Meta00Error::NonFiniteThreshold(self.threshold));
        }

        if operators.is_empty() {
            return Ok(None);
        }

        let phi_before = phi(obstruction);
        if !phi_before.is_finite() {
            return Err(Meta00Error::NonFinitePhiBefore(phi_before));
        }

        if phi_before <= self.threshold {
            return Ok(None);
        }

        let mut best: Option<Meta00Selection> = None;

        for (index, operator) in operators.iter().enumerate() {
            let next = match operator.apply(obstruction.clone()) {
                Ok(n) => n,
                Err(_) => continue, // Ignore failed operators
            };

            if !self.is_admissible(operator.as_ref(), obstruction, &next) {
                continue;
            }

            let phi_after = phi(&next);
            if !phi_after.is_finite() {
                return Err(Meta00Error::NonFinitePhiAfter {
                    index,
                    value: phi_after,
                });
            }

            let phi_delta = phi_before - phi_after;
            if phi_delta <= 0.0 {
                continue;
            } // Must strictly decrease Φ

            let candidate = match Meta00Selection::new(
                index,
                phi_before,
                phi_after,
                operator.kind() == OperatorKind::Lambda,
            ) {
                Ok(sel) => sel,
                Err(e) => return Err(Meta00Error::SelectionConstructorFailed(e)),
            };

            best = match best {
                None => Some(candidate),
                Some(current_best) => {
                    if candidate.phi_delta() > current_best.phi_delta() + SCORE_EPS {
                        Some(candidate)
                    } else if (candidate.phi_delta() - current_best.phi_delta()).abs() < SCORE_EPS
                        && candidate.selected_is_lambda()
                        && !current_best.selected_is_lambda()
                    {
                        // Tie-break: favor lambda
                        Some(candidate)
                    } else {
                        Some(current_best)
                    }
                }
            };
        }

        Ok(best)
    }

    fn is_admissible(
        &self,
        operator: &dyn Operator,
        obstruction: &Obstruction,
        next: &Obstruction,
    ) -> bool {
        match operator.kind() {
            OperatorKind::Lambda => next.dimension() == obstruction.dimension(),
            OperatorKind::Reducer => {
                next.dimension() == obstruction.dimension()
                    && support_size(next, SUPPORT_EPS) <= support_size(obstruction, SUPPORT_EPS)
            }
            OperatorKind::Transform => next.dimension() == obstruction.dimension(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    struct MockOperator {
        kind: OperatorKind,
        output: Result<Obstruction, OperatorFailure>,
    }

    impl Operator for MockOperator {
        fn kind(&self) -> OperatorKind {
            self.kind
        }
        fn apply(&self, _obs: Obstruction) -> Result<Obstruction, OperatorFailure> {
            self.output.clone()
        }
    }

    #[test]
    fn empty_candidate_set() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap();
        let res = selector.select(&obs, &[]);
        assert_eq!(res, Ok(None));
    }

    #[test]
    fn non_finite_threshold_rejected() {
        let selector = Meta00GreedyPhiSelector {
            threshold: f64::NAN,
        };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap();
        let res = selector.select(&obs, &[]);
        assert!(matches!(res, Err(Meta00Error::NonFiniteThreshold(_))));
    }

    #[test]
    fn below_threshold_noop() {
        let selector = Meta00GreedyPhiSelector { threshold: 5.0 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap(); // phi = 3.0
        let ops: Vec<Box<dyn Operator>> = vec![Box::new(MockOperator {
            kind: OperatorKind::Lambda,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
                vec![0.5, 0.5],
            )
            .unwrap()),
        })];
        let res = selector.select(&obs, &ops);
        assert_eq!(res, Ok(None));
    }

    #[test]
    fn non_decreasing_phi_rejection() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap(); // phi = 3.0
                   // Next phi = 4.0
        let ops: Vec<Box<dyn Operator>> = vec![Box::new(MockOperator {
            kind: OperatorKind::Lambda,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
                vec![2.0, 2.0],
            )
            .unwrap()),
        })];
        let res = selector.select(&obs, &ops);
        assert_eq!(res, Ok(None)); // Filtered out, no valid candidates
    }

    #[test]
    fn lambda_dimension_rejection() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap(); // dim=2
                   // Output dim=1, even with lower phi, should reject
        let ops: Vec<Box<dyn Operator>> = vec![Box::new(MockOperator {
            kind: OperatorKind::Lambda,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 1 },
                vec![1.0],
            )
            .unwrap()),
        })];
        let res = selector.select(&obs, &ops);
        assert_eq!(res, Ok(None));
    }

    #[test]
    fn reducer_support_rule() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 3 },
            vec![1.0, 0.0, 0.0],
        )
        .unwrap(); // support=1
                   // Output support=2 (increases support)
        let ops: Vec<Box<dyn Operator>> = vec![Box::new(MockOperator {
            kind: OperatorKind::Reducer,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 3 },
                vec![0.5, 0.1, 0.0],
            )
            .unwrap()),
        })];
        let res = selector.select(&obs, &ops);
        assert_eq!(res, Ok(None));
    }

    #[test]
    fn tie_break_favoring_lambda() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![2.0, 2.0],
        )
        .unwrap(); // phi = 4.0

        let op1 = Box::new(MockOperator {
            kind: OperatorKind::Transform,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
                vec![1.0, 1.0],
            )
            .unwrap()), // phi = 2.0
        });
        let op2 = Box::new(MockOperator {
            kind: OperatorKind::Lambda,
            output: Ok(Obstruction::new(
                crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
                vec![1.0, 1.0],
            )
            .unwrap()), // phi = 2.0 exactly same
        });

        // The lambda is second, so it should explicitly override during tie-break.
        let ops: Vec<Box<dyn Operator>> = vec![op1, op2];
        let res = selector.select(&obs, &ops).unwrap().unwrap();
        assert_eq!(res.selected_index(), 1); // Selected op2 (Lambda)
        assert!(res.selected_is_lambda());
    }

    #[test]
    fn operator_failure_ignored() {
        let selector = Meta00GreedyPhiSelector { threshold: 0.1 };
        let obs = Obstruction::new(
            crate::obstruction_engine::types::Topology::Independent { edge_count: 2 },
            vec![1.0, 2.0],
        )
        .unwrap();
        let ops: Vec<Box<dyn Operator>> = vec![Box::new(MockOperator {
            kind: OperatorKind::Lambda,
            output: Err(OperatorFailure::ComputationFailed),
        })];
        let res = selector.select(&obs, &ops);
        assert_eq!(res, Ok(None));
    }
}
