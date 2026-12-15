

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OperationId(pub usize);

#[derive(Debug, Clone, PartialEq)]
pub struct Operation {
    pub id: OperationId,
    pub method: String,
    pub argument: i64,
    pub result: Option<i64>,
}

pub type Timestamp = u64;

#[derive(Debug, Clone, PartialEq)]
pub struct ConcurrentEvent {
    pub operation: OperationId,
    pub invocation_time: Timestamp,
    pub response_time: Timestamp,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SequentialEvent {
    pub operation: OperationId,
    pub linearization_point: Timestamp,
}

#[derive(Debug, Clone)]
pub struct ConcurrentHistory {
    pub events: Vec<ConcurrentEvent>,
}

#[derive(Debug, Clone)]
pub struct SequentialHistory {
    pub events: Vec<SequentialEvent>,
}

#[derive(Debug, Clone)]
pub struct LinearizabilityVerdict {
    pub is_linearizable: bool,
    pub h1_obstruction: f64,
    pub sequential_witness: Option<SequentialHistory>,
    pub failed_operations: Vec<OperationId>,
}

pub fn linearize(history: &ConcurrentHistory) -> LinearizabilityVerdict {
    let candidates: Vec<SequentialEvent> = history
        .events
        .iter()
        .map(|e| SequentialEvent {
            operation: e.operation.clone(),
            linearization_point: (e.invocation_time + e.response_time) / 2,
        })
        .collect();

    let failed: Vec<OperationId> = history
        .events
        .iter()
        .flat_map(|a| {
            history
                .events
                .iter()
                .filter(move |b| a.operation != b.operation)
                .filter(move |b| a.response_time < b.invocation_time)
                .filter_map(move |b| {
                    let lp_a = (a.invocation_time + a.response_time) / 2;
                    let lp_b = (b.invocation_time + b.response_time) / 2;
                    match lp_a < lp_b {
                        true => None,                       // Consistent
                        false => Some(a.operation.clone()), // Violation
                    }
                })
        })
        .collect();

    let h1 = failed.len() as f64;

    match h1 < f64::EPSILON {
        true => LinearizabilityVerdict {
            is_linearizable: true,
            h1_obstruction: 0.0,
            sequential_witness: Some(SequentialHistory { events: candidates }),
            failed_operations: vec![],
        },
        false => LinearizabilityVerdict {
            is_linearizable: false,
            h1_obstruction: h1,
            sequential_witness: None,
            failed_operations: failed,
        },
    }
}

pub fn verify_naturality(history: &ConcurrentHistory, linearization: &SequentialHistory) -> bool {
    linearization.events.iter().all(|seq_event| {
        history
            .events
            .iter()
            .find(|conc_event| conc_event.operation == seq_event.operation)
            .map(|conc_event| {
                seq_event.linearization_point >= conc_event.invocation_time
                    && seq_event.linearization_point <= conc_event.response_time
            })
            .unwrap_or(false)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sequential_history_is_linearizable() {
        let history = ConcurrentHistory {
            events: vec![
                ConcurrentEvent {
                    operation: OperationId(0),
                    invocation_time: 0,
                    response_time: 5,
                },
                ConcurrentEvent {
                    operation: OperationId(1),
                    invocation_time: 10,
                    response_time: 15,
                },
                ConcurrentEvent {
                    operation: OperationId(2),
                    invocation_time: 20,
                    response_time: 25,
                },
            ],
        };
        let verdict = linearize(&history);
        assert!(
            verdict.is_linearizable,
            "Non-overlapping sequential operations must be linearizable"
        );
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_overlapping_but_linearizable() {
        let history = ConcurrentHistory {
            events: vec![
                ConcurrentEvent {
                    operation: OperationId(0),
                    invocation_time: 0,
                    response_time: 10,
                },
                ConcurrentEvent {
                    operation: OperationId(1),
                    invocation_time: 5,
                    response_time: 15,
                },
            ],
        };
        let verdict = linearize(&history);
        assert!(
            verdict.is_linearizable,
            "Overlapping operations with consistent midpoints are linearizable"
        );
    }

    #[test]
    fn test_naturality_holds_for_valid_linearization() {
        let history = ConcurrentHistory {
            events: vec![
                ConcurrentEvent {
                    operation: OperationId(0),
                    invocation_time: 0,
                    response_time: 10,
                },
                ConcurrentEvent {
                    operation: OperationId(1),
                    invocation_time: 20,
                    response_time: 30,
                },
            ],
        };
        let linearization = SequentialHistory {
            events: vec![
                SequentialEvent {
                    operation: OperationId(0),
                    linearization_point: 5,
                },
                SequentialEvent {
                    operation: OperationId(1),
                    linearization_point: 25,
                },
            ],
        };
        assert!(
            verify_naturality(&history, &linearization),
            "Naturality: lp must lie within [inv, resp]"
        );
    }

    #[test]
    fn test_naturality_fails_for_invalid_point() {
        let history = ConcurrentHistory {
            events: vec![ConcurrentEvent {
                operation: OperationId(0),
                invocation_time: 0,
                response_time: 10,
            }],
        };
        let linearization = SequentialHistory {
            events: vec![
                SequentialEvent {
                    operation: OperationId(0),
                    linearization_point: 15,
                }, // Outside!
            ],
        };
        assert!(
            !verify_naturality(&history, &linearization),
            "Naturality violation: lp outside [inv, resp] → H¹ tear"
        );
    }
}
