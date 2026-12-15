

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
