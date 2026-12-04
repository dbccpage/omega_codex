use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Tape {
    head: i32,
    cells: BTreeMap<i32, bool>,
}

impl Tape {
    fn successors(&self) -> Vec<Self> {
        let mut next = Vec::new();
        for dx in [-1, 1] {
            let mut tape = self.clone();
            tape.head += dx;
            next.push(tape);
        }
        for symbol in [None, Some(false), Some(true)] {
            let mut tape = self.clone();
            if let Some(bit) = symbol {
                tape.cells.insert(tape.head, bit);
            } else {
                tape.cells.remove(&tape.head);
            }
            next.push(tape);
        }
        next
    }
}

#[test]
fn shortest_tapes_from_blank() {
    // Keeping both bit values distinguishes recoloring from writing a fresh mark.
    let limit = 9;
    let blank = Tape::default();
    let mut seen = BTreeSet::from([blank.clone()]);
    let mut queue = VecDeque::from([(blank, 0usize)]);
    let mut first_at_length = BTreeMap::new();
    while let Some((tape, distance)) = queue.pop_front() {
        first_at_length.entry(tape.cells.len()).or_insert(distance);
        assert!(distance >= (2 * tape.cells.len()).saturating_sub(1));
        if distance < limit {
            for next in tape.successors() {
                if seen.insert(next.clone()) {
                    queue.push_back((next, distance + 1));
                }
            }
        }
    }
    assert_eq!(
        first_at_length.into_iter().collect::<Vec<_>>(),
        [(0, 0), (1, 1), (2, 3), (3, 5), (4, 7), (5, 9)]
    );
}

#[test]
fn descending_controller_places_each_mark_at_the_claimed_cost() {
    for target in 0..=128 {
        let mut remaining = target;
        let mut tape = Tape::default();
        let mut steps = 0usize;
        while remaining > 0 {
            if tape.cells.contains_key(&tape.head) {
                tape.head += 1;
            } else {
                tape.cells.insert(tape.head, true);
                remaining -= 1;
            }
            steps += 1;
        }
        assert_eq!(
            tape.cells.keys().copied().collect::<Vec<_>>(),
            (0..target).collect::<Vec<_>>()
        );
        assert!(tape.cells.values().all(|&bit| bit));
        assert_eq!(steps, (2 * target as usize).saturating_sub(1));
    }
}
