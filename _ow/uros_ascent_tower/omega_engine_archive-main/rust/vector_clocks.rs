// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__vector_clocks.rs bytes=11463 sha256=742530a90fac354498345db5198758ce4ad7a4b2d9a538f746f8c1cd7b0bfe22
//! --- yaml
//! title: vector_clocks
//! file_name: vector_clocks.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/vector_clocks.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Functorial Causality
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 535 — Vector Clocks and Lamport Timestamps as Functors
//!
//! **Theorem (Lamport, 1978; Fidge/Mattern, 1988):**
//! Vector clocks and Lamport timestamps are functors from the event
//! partial order to a clock domain that faithfully (resp. monotonically)
//! encode the causal structure of a distributed computation.
//!
//! **Topological Recast:**
//! Let $(\mathcal{E}, \to)$ be the category of events with the
//! "happened-before" partial order as morphisms. Define:
//!
//! **Lamport Clock:** A functor $L: (\mathcal{E}, \to) \to (\mathbb{N}, \leq)$
//! that is monotone: $a \to b \implies L(a) < L(b)$.
//! **Not faithful:** $L(a) < L(b) \not\Rightarrow a \to b$ (concurrent events
//! may receive ordered timestamps).
//!
//! **Vector Clock:** A functor $V: (\mathcal{E}, \to) \to (\mathbb{N}^n, \leq)$
//! that is **faithful**: $V(a) < V(b) \iff a \to b$.
//! This means vector clocks are an **embedding** of the causal structure
//! into a lattice. The causal order is perfectly recoverable.
//!
//! **The Obstruction:**
//! The gap between Lamport and Vector clocks is an $H^1$ obstruction:
//! Lamport clocks lose causal information (the functor is not faithful),
//! creating "false causality" where concurrent events appear ordered.
//! Vector clocks close this gap at the cost of $O(n)$ space per event.
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: functors, partial orders)
//! peer → Bounty 526 (CRDTs: vector clocks for causal delivery)
//! peer → Bounty 528 (Linearizability: total ordering from partial)
//!  up  → Bounty 529 (2PC/3PC: causal ordering in transactions)
//! ```

// ============================================================================
// Core Types: The Event Partial Order
// ============================================================================

/// A process identifier in the distributed system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProcessId(pub usize);

/// An event in the distributed computation.
/// Categorically: an object in the event category (E, →).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Event {
    pub process: ProcessId,
    pub local_sequence: u64,
}

/// A Lamport timestamp: a single scalar clock value.
/// The functor L: (E, →) → (N, ≤).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LamportTimestamp(pub u64);

/// A vector clock: an n-dimensional clock vector.
/// The functor V: (E, →) → (N^n, ≤).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VectorClock {
    pub entries: Vec<u64>,
}

/// The causal relationship between two events.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CausalOrder {
    /// a → b: a happened before b
    HappenedBefore,
    /// b → a: b happened before a
    HappenedAfter,
    /// a ∥ b: concurrent (no causal relationship)
    Concurrent,
}

// ============================================================================
// Lamport Timestamps: The Monotone (Non-Faithful) Functor
// ============================================================================

/// Applies the Lamport clock functor to a local event.
///
/// **Rule (Lamport, 1978):**
/// - On local event: L(e) = L(prev) + 1
/// - On send:        attach L(send_event) to message
/// - On receive:     L(recv) = max(L(recv_prev), L(msg)) + 1
pub fn lamport_local_event(current: LamportTimestamp) -> LamportTimestamp {
    LamportTimestamp(current.0 + 1)
}

/// Lamport receive event: max(local, received) + 1.
pub fn lamport_receive(local: LamportTimestamp, received: LamportTimestamp) -> LamportTimestamp {
    LamportTimestamp(local.0.max(received.0) + 1)
}

/// Demonstrates the non-faithfulness of Lamport clocks.
///
/// Returns true if L(a) < L(b) but a and b are actually concurrent.
/// This is the H¹ information loss.
pub fn lamport_has_false_causality(
    ts_a: LamportTimestamp,
    ts_b: LamportTimestamp,
    actual_relation: CausalOrder,
) -> bool {
    match (ts_a < ts_b, actual_relation) {
        (true, CausalOrder::Concurrent) => true, // False causality!
        _ => false,
    }
}

// ============================================================================
// Vector Clocks: The Faithful Functor
// ============================================================================

impl VectorClock {
    /// Creates a zero vector clock for n processes.
    pub fn new(n: usize) -> Self {
        VectorClock {
            entries: vec![0; n],
        }
    }

    /// Local event: increment own component.
    /// V(e)[i] = V(prev)[i] + 1 for process i.
    pub fn local_event(&self, process: usize) -> Self {
        let entries: Vec<u64> = self
            .entries
            .iter()
            .enumerate()
            .map(|(i, &v)| match i == process {
                true => v + 1,
                false => v,
            })
            .collect();
        VectorClock { entries }
    }

    /// Receive event: pointwise max then increment own component.
    /// V(recv)[j] = max(V(recv_prev)[j], V(msg)[j]) for all j,
    /// then V(recv)[i] += 1 for the receiving process i.
    pub fn receive(&self, message_clock: &VectorClock, process: usize) -> Self {
        let entries: Vec<u64> = self
            .entries
            .iter()
            .zip(message_clock.entries.iter())
            .enumerate()
            .map(|(i, (&local, &remote))| {
                let merged = local.max(remote);
                match i == process {
                    true => merged + 1,
                    false => merged,
                }
            })
            .collect();
        VectorClock { entries }
    }

    /// Determines the causal ordering between two vector clocks.
    ///
    /// **Theorem (Fidge/Mattern):** Vector clocks are faithful:
    /// V(a) < V(b) ⟺ a → b.
    ///
    /// V(a) < V(b) iff V(a)[i] ≤ V(b)[i] for all i, with at least one strict.
    /// V(a) ∥ V(b) (concurrent) iff neither V(a) ≤ V(b) nor V(b) ≤ V(a).
    pub fn compare(&self, other: &VectorClock) -> CausalOrder {
        let all_leq_self = self
            .entries
            .iter()
            .zip(other.entries.iter())
            .all(|(&a, &b)| a <= b);

        let all_leq_other = other
            .entries
            .iter()
            .zip(self.entries.iter())
            .all(|(&b, &a)| b <= a);

        let strictly_less = all_leq_self && self.entries != other.entries;
        let strictly_greater = all_leq_other && self.entries != other.entries;

        match (strictly_less, strictly_greater) {
            (true, false) => CausalOrder::HappenedBefore,
            (false, true) => CausalOrder::HappenedAfter,
            _ => CausalOrder::Concurrent,
        }
    }
}

/// Computes the H¹ obstruction measuring the information loss between
/// Lamport timestamps and vector clocks.
///
/// **Theorem:** The gap is non-zero when concurrent events receive
/// ordered Lamport timestamps (false causality). The obstruction count
/// measures how many event pairs are incorrectly ordered by Lamport
/// but correctly identified as concurrent by vector clocks.
pub fn h1_causality_gap(events: &[(LamportTimestamp, VectorClock)]) -> f64 {
    let false_causalities: usize = events
        .iter()
        .enumerate()
        .flat_map(|(i, (lt_a, vc_a))| {
            events.iter().skip(i + 1).filter_map(move |(lt_b, vc_b)| {
                let vc_order = vc_a.compare(vc_b);
                let lt_ordered = *lt_a < *lt_b || *lt_b < *lt_a;
                match (lt_ordered, vc_order) {
                    (true, CausalOrder::Concurrent) => Some(()),
                    _ => None,
                }
            })
        })
        .count();

    false_causalities as f64
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lamport_monotonicity() {
        let t0 = LamportTimestamp(0);
        let t1 = lamport_local_event(t0);
        let t2 = lamport_local_event(t1);
        assert!(t0 < t1, "Lamport: monotone after local event");
        assert!(t1 < t2, "Lamport: monotone after second event");
    }

    #[test]
    fn test_lamport_receive_takes_max() {
        let local = LamportTimestamp(3);
        let received = LamportTimestamp(7);
        let result = lamport_receive(local, received);
        assert_eq!(result.0, 8, "Lamport receive: max(3, 7) + 1 = 8");
    }

    #[test]
    fn test_lamport_false_causality() {
        // Two concurrent events that get ordered Lamport timestamps
        let ts_a = LamportTimestamp(5);
        let ts_b = LamportTimestamp(10);
        let has_false = lamport_has_false_causality(ts_a, ts_b, CausalOrder::Concurrent);
        assert!(
            has_false,
            "Lamport non-faithfulness: concurrent events appear causally ordered"
        );
    }

    #[test]
    fn test_vector_clock_faithful_causality() {
        // Process 0 sends to Process 1
        let vc0 = VectorClock::new(2).local_event(0); // [1, 0]
        let vc1 = VectorClock::new(2).receive(&vc0, 1); // [1, 1]
        assert_eq!(
            vc0.compare(&vc1),
            CausalOrder::HappenedBefore,
            "Vector clock: send → receive is causal"
        );
    }

    #[test]
    fn test_vector_clock_concurrent_detection() {
        // Two independent events on different processes
        let vc0 = VectorClock::new(2).local_event(0); // [1, 0]
        let vc1 = VectorClock::new(2).local_event(1); // [0, 1]
        assert_eq!(
            vc0.compare(&vc1),
            CausalOrder::Concurrent,
            "Vector clock: independent events are concurrent (faithful)"
        );
    }

    #[test]
    fn test_h1_gap_detects_lamport_information_loss() {
        // Two concurrent events with ordered Lamport timestamps
        let vc_a = VectorClock::new(2).local_event(0); // [1, 0]
        let vc_b = VectorClock::new(2).local_event(1); // [0, 1]
        let events = vec![(LamportTimestamp(5), vc_a), (LamportTimestamp(10), vc_b)];
        let h1 = h1_causality_gap(&events);
        assert!(
            h1 > 0.0,
            "H¹ > 0: Lamport loses causal information vs vector clocks"
        );
    }

    #[test]
    fn test_h1_gap_zero_for_causal_events() {
        // Causally ordered events: no information loss
        let vc_a = VectorClock::new(2).local_event(0); // [1, 0]
        let vc_b = vc_a.receive(&vc_a, 1); // [1, 1]
        let events = vec![(LamportTimestamp(1), vc_a), (LamportTimestamp(2), vc_b)];
        let h1 = h1_causality_gap(&events);
        assert_eq!(
            h1, 0.0,
            "H¹ = 0: Lamport correctly orders causally related events"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__vector_clocks.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vector_clocks.rs bytes=6251 sha256=d6fbc9dac6c38f15ccf21843e0e96a1720da1f2629921377e7e8d2dd5aab1381


#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProcessId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Event {
    pub process: ProcessId,
    pub local_sequence: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LamportTimestamp(pub u64);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VectorClock {
    pub entries: Vec<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CausalOrder {
    HappenedBefore,
    HappenedAfter,
    Concurrent,
}

pub fn lamport_local_event(current: LamportTimestamp) -> LamportTimestamp {
    LamportTimestamp(current.0 + 1)
}

pub fn lamport_receive(local: LamportTimestamp, received: LamportTimestamp) -> LamportTimestamp {
    LamportTimestamp(local.0.max(received.0) + 1)
}

pub fn lamport_has_false_causality(
    ts_a: LamportTimestamp,
    ts_b: LamportTimestamp,
    actual_relation: CausalOrder,
) -> bool {
    match (ts_a < ts_b, actual_relation) {
        (true, CausalOrder::Concurrent) => true, // False causality!
        _ => false,
    }
}

impl VectorClock {
    pub fn new(n: usize) -> Self {
        VectorClock {
            entries: vec![0; n],
        }
    }

    pub fn local_event(&self, process: usize) -> Self {
        let entries: Vec<u64> = self
            .entries
            .iter()
            .enumerate()
            .map(|(i, &v)| match i == process {
                true => v + 1,
                false => v,
            })
            .collect();
        VectorClock { entries }
    }

    pub fn receive(&self, message_clock: &VectorClock, process: usize) -> Self {
        let entries: Vec<u64> = self
            .entries
            .iter()
            .zip(message_clock.entries.iter())
            .enumerate()
            .map(|(i, (&local, &remote))| {
                let merged = local.max(remote);
                match i == process {
                    true => merged + 1,
                    false => merged,
                }
            })
            .collect();
        VectorClock { entries }
    }

    pub fn compare(&self, other: &VectorClock) -> CausalOrder {
        let all_leq_self = self
            .entries
            .iter()
            .zip(other.entries.iter())
            .all(|(&a, &b)| a <= b);

        let all_leq_other = other
            .entries
            .iter()
            .zip(self.entries.iter())
            .all(|(&b, &a)| b <= a);

        let strictly_less = all_leq_self && self.entries != other.entries;
        let strictly_greater = all_leq_other && self.entries != other.entries;

        match (strictly_less, strictly_greater) {
            (true, false) => CausalOrder::HappenedBefore,
            (false, true) => CausalOrder::HappenedAfter,
            _ => CausalOrder::Concurrent,
        }
    }
}

pub fn h1_causality_gap(events: &[(LamportTimestamp, VectorClock)]) -> f64 {
    let false_causalities: usize = events
        .iter()
        .enumerate()
        .flat_map(|(i, (lt_a, vc_a))| {
            events.iter().skip(i + 1).filter_map(move |(lt_b, vc_b)| {
                let vc_order = vc_a.compare(vc_b);
                let lt_ordered = *lt_a < *lt_b || *lt_b < *lt_a;
                match (lt_ordered, vc_order) {
                    (true, CausalOrder::Concurrent) => Some(()),
                    _ => None,
                }
            })
        })
        .count();

    false_causalities as f64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lamport_monotonicity() {
        let t0 = LamportTimestamp(0);
        let t1 = lamport_local_event(t0);
        let t2 = lamport_local_event(t1);
        assert!(t0 < t1, "Lamport: monotone after local event");
        assert!(t1 < t2, "Lamport: monotone after second event");
    }

    #[test]
    fn test_lamport_receive_takes_max() {
        let local = LamportTimestamp(3);
        let received = LamportTimestamp(7);
        let result = lamport_receive(local, received);
        assert_eq!(result.0, 8, "Lamport receive: max(3, 7) + 1 = 8");
    }

    #[test]
    fn test_lamport_false_causality() {
        let ts_a = LamportTimestamp(5);
        let ts_b = LamportTimestamp(10);
        let has_false = lamport_has_false_causality(ts_a, ts_b, CausalOrder::Concurrent);
        assert!(
            has_false,
            "Lamport non-faithfulness: concurrent events appear causally ordered"
        );
    }

    #[test]
    fn test_vector_clock_faithful_causality() {
        let vc0 = VectorClock::new(2).local_event(0); // [1, 0]
        let vc1 = VectorClock::new(2).receive(&vc0, 1); // [1, 1]
        assert_eq!(
            vc0.compare(&vc1),
            CausalOrder::HappenedBefore,
            "Vector clock: send → receive is causal"
        );
    }

    #[test]
    fn test_vector_clock_concurrent_detection() {
        let vc0 = VectorClock::new(2).local_event(0); // [1, 0]
        let vc1 = VectorClock::new(2).local_event(1); // [0, 1]
        assert_eq!(
            vc0.compare(&vc1),
            CausalOrder::Concurrent,
            "Vector clock: independent events are concurrent (faithful)"
        );
    }

    #[test]
    fn test_h1_gap_detects_lamport_information_loss() {
        let vc_a = VectorClock::new(2).local_event(0); // [1, 0]
        let vc_b = VectorClock::new(2).local_event(1); // [0, 1]
        let events = vec![(LamportTimestamp(5), vc_a), (LamportTimestamp(10), vc_b)];
        let h1 = h1_causality_gap(&events);
        assert!(
            h1 > 0.0,
            "H¹ > 0: Lamport loses causal information vs vector clocks"
        );
    }

    #[test]
    fn test_h1_gap_zero_for_causal_events() {
        let vc_a = VectorClock::new(2).local_event(0); // [1, 0]
        let vc_b = vc_a.receive(&vc_a, 1); // [1, 1]
        let events = vec![(LamportTimestamp(1), vc_a), (LamportTimestamp(2), vc_b)];
        let h1 = h1_causality_gap(&events);
        assert_eq!(
            h1, 0.0,
            "H¹ = 0: Lamport correctly orders causally related events"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vector_clocks.rs
