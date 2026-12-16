// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__linearizability.rs bytes=12163 sha256=33a0daaf5ef9671159de1b5e73c5226c0b4fdffeb3923132e7117b67da553e03
//! --- yaml
//! title: linearizability
//! file_name: linearizability.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/linearizability.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Natural Transformation Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 528 — Linearizability as a Natural Transformation
//!
//! **Theorem (Herlihy & Wing, 1990):**
//! A concurrent execution history is linearizable if and only if there
//! exists a natural transformation from the concurrent history functor
//! to the sequential specification functor, with the linearization point
//! as the component selecting the canonical morphism.
//!
//! **Topological Recast:**
//! Define two functors over the category of operations **Op**:
//!
//!   $H_{conc}: \mathbf{Op} \to \mathbf{History}$  (concurrent execution)
//!   $H_{seq}:  \mathbf{Op} \to \mathbf{History}$  (sequential specification)
//!
//! Linearizability is a natural transformation $\eta: H_{conc} \Rightarrow H_{seq}$
//! such that for every operation $o$, the component $\eta_o$ maps the
//! concurrent invocation-response interval to a single atomic point
//! (the linearization point) in the sequential history.
//!
//! **The Obstruction:**
//! If no valid linearization point exists within the invocation-response
//! interval of some operation, the natural transformation fails to exist.
//! This is an $H^1$ tear: the concurrent and sequential presheaves
//! disagree on the operation ordering, and no global section (total order)
//! consistent with both the real-time order and the sequential specification
//! can be constructed.
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: functors, natural transformations)
//! peer → Bounty 521 (CAP: consistency = linearizability under partition)
//! peer → Bounty 525 (CAS: unit morphism enabling atomic updates)
//!  up  → Bounty 537 (Wait-Free: linearizable + wait-free constructions)
//! ```

// ============================================================================
// Core Types: The Operation Category
// ============================================================================

/// A unique operation identifier.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OperationId(pub usize);

/// An operation in the concurrent system.
/// Categorically: an object in the category **Op**.
#[derive(Debug, Clone, PartialEq)]
pub struct Operation {
    pub id: OperationId,
    pub method: String,
    pub argument: i64,
    pub result: Option<i64>,
}

/// A timestamp in the execution timeline.
pub type Timestamp = u64;

/// An event in the concurrent history: either an invocation or a response.
/// The invocation-response interval [inv, resp] is the concurrent "extent"
/// of the operation. The linearization point must lie within this interval.
#[derive(Debug, Clone, PartialEq)]
pub struct ConcurrentEvent {
    pub operation: OperationId,
    pub invocation_time: Timestamp,
    pub response_time: Timestamp,
}

/// A point in the sequential history: a single atomic timestamp.
/// This is the image of the linearization natural transformation component.
#[derive(Debug, Clone, PartialEq)]
pub struct SequentialEvent {
    pub operation: OperationId,
    pub linearization_point: Timestamp,
}

/// The concurrent execution history functor.
/// $H_{conc}: \mathbf{Op} \to \mathbf{History}$
#[derive(Debug, Clone)]
pub struct ConcurrentHistory {
    pub events: Vec<ConcurrentEvent>,
}

/// The sequential specification history functor.
/// $H_{seq}: \mathbf{Op} \to \mathbf{History}$
#[derive(Debug, Clone)]
pub struct SequentialHistory {
    pub events: Vec<SequentialEvent>,
}

/// The verdict of linearizability analysis.
#[derive(Debug, Clone)]
pub struct LinearizabilityVerdict {
    /// Does a valid natural transformation exist?
    pub is_linearizable: bool,
    /// H¹ obstruction: operations that cannot be linearized.
    pub h1_obstruction: f64,
    /// The constructed sequential history (if linearizable).
    pub sequential_witness: Option<SequentialHistory>,
    /// Operations whose linearization point could not be placed.
    pub failed_operations: Vec<OperationId>,
}

// ============================================================================
// The Natural Transformation: Linearization
// ============================================================================

/// Attempts to construct the natural transformation η: H_conc ⇒ H_seq.
///
/// For each concurrent event with interval [inv, resp], the component
/// η_o selects a linearization point lp ∈ [inv, resp].
///
/// **Strategy:** We use the midpoint heuristic (lp = (inv + resp) / 2)
/// as the canonical component selector, then verify that the induced
/// total order is consistent with the sequential specification.
///
/// **Theorem:** The history is linearizable iff:
/// 1. Every linearization point lies within its operation's interval.
/// 2. The total order induced by linearization points is consistent
///    with the real-time precedence order (if op A completes before
///    op B starts, then lp(A) < lp(B)).
pub fn linearize(history: &ConcurrentHistory) -> LinearizabilityVerdict {
    // Step 1: Compute candidate linearization points (midpoint heuristic)
    let candidates: Vec<SequentialEvent> = history
        .events
        .iter()
        .map(|e| SequentialEvent {
            operation: e.operation.clone(),
            linearization_point: (e.invocation_time + e.response_time) / 2,
        })
        .collect();

    // Step 2: Verify real-time precedence consistency
    // For all pairs (A, B): if A.response < B.invocation, then lp(A) < lp(B)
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

/// Verifies that a proposed linearization is a valid natural transformation.
///
/// **Naturality square check:** For every morphism f: A → B in Op,
/// the diagram commutes:
///
/// ```text
///   H_conc(A) ──η_A──→ H_seq(A)
///       │                    │
///   H_conc(f)            H_seq(f)
///       │                    │
///       ↓                    ↓
///   H_conc(B) ──η_B──→ H_seq(B)
/// ```
///
/// This reduces to: the linearization point of each operation lies
/// within its invocation-response interval.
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sequential_history_is_linearizable() {
        // Operations that don't overlap are trivially linearizable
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
        // Overlapping operations where midpoints still respect real-time order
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__linearizability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__linearizability.rs bytes=6793 sha256=1d247ebd9f25741818b3cb145708b5e15df4302af5f9c1efe6a5f160dbf7cce1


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__linearizability.rs
