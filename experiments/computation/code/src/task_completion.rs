use std::collections::{BTreeMap, BTreeSet};

// A report selects a row of this table. A tag indexes a distinct answer in that row.
pub struct TaskCodebook {
    answers: BTreeMap<usize, Vec<usize>>,
}

impl TaskCodebook {
    pub fn from_states(states: &[(usize, usize)]) -> Self {
        let mut groups = BTreeMap::<usize, BTreeSet<usize>>::new();
        for &(report, answer) in states {
            groups.entry(report).or_default().insert(answer);
        }
        Self {
            answers: groups
                .into_iter()
                .map(|(r, a)| (r, a.into_iter().collect()))
                .collect(),
        }
    }

    pub fn capacity(&self) -> usize {
        self.answers.values().map(Vec::len).max().unwrap_or(0)
    }

    pub fn encode(&self, report: usize, answer: usize) -> Option<usize> {
        self.answers.get(&report)?.binary_search(&answer).ok()
    }

    pub fn decode(&self, report: usize, tag: usize) -> Option<usize> {
        self.answers.get(&report)?.get(tag).copied()
    }
}

// Search every tagging of the listed states. A proposed decoder exists exactly
// when its table entries never receive incompatible answers.
#[cfg(test)]
fn decoder_exists(states: &[(usize, usize)], width: usize) -> bool {
    (0..width.pow(states.len() as u32)).any(|mut code| {
        let mut table = std::collections::HashMap::new();
        for &(report, answer) in states {
            let slot = (report, code % width);
            code /= width;
            if table
                .insert(slot, answer)
                .is_some_and(|prior| prior != answer)
            {
                return false;
            }
        }
        true
    })
}

#[test]
fn minimum_matches_exhaustive_encoders() {
    let mut tables = 0;
    for n in 0..=4 {
        for mut id in 0..6usize.pow(n) {
            let states: Vec<_> = (0..n)
                .map(|_| {
                    let cell = id % 6;
                    id /= 6;
                    (cell / 3, cell % 3)
                })
                .collect();
            let book = TaskCodebook::from_states(&states);
            for limit in 0..=3 {
                assert_eq!(decoder_exists(&states, limit), book.capacity() <= limit);
            }
            for &(report, answer) in &states {
                let tag = book.encode(report, answer).unwrap();
                assert_eq!(book.decode(report, tag), Some(answer));
            }
            assert_eq!(book.decode(2, 0), None);
            assert_eq!(book.decode(0, book.capacity()), None);
            tables += 1;
        }
    }
    assert_eq!(tables, 1555);
}

#[test]
fn same_report_can_have_different_tasks() {
    let full: Vec<_> = (0usize..8).map(|x| (x >> 2, x)).collect();
    let parity: Vec<_> = (0usize..8)
        .map(|x| (x >> 2, x.count_ones() as usize % 2))
        .collect();
    let coarse: Vec<_> = full.iter().map(|&(_, x)| (0, x)).collect();
    assert_eq!(TaskCodebook::from_states(&full).capacity(), 4);
    assert_eq!(TaskCodebook::from_states(&parity).capacity(), 2);
    assert_eq!(TaskCodebook::from_states(&coarse).capacity(), 8);
}

#[test]
fn triangle_prices_a_shared_code() {
    let pairs = [(0, 1), (1, 2), (2, 0)];
    let states: Vec<_> = pairs
        .iter()
        .enumerate()
        .flat_map(|(r, &(a, b))| [(r, a), (r, b)])
        .collect();
    assert_eq!(TaskCodebook::from_states(&states).capacity(), 2);
    for colors in 1usize..=3 {
        let valid = (0..colors.pow(3))
            .filter(|&palette| {
                let tag = |a: usize| (palette / colors.pow(a as u32)) % colors;
                pairs.iter().all(|&(a, b)| tag(a) != tag(b))
            })
            .count();
        assert_eq!(valid, if colors == 3 { 6 } else { 0 });
    }
}

#[test]
fn retaining_a_copy_changes_interference() {
    // First qubit is the input. The second is a clean record bit.
    fn hadamard([a, b, c, d]: [i32; 4]) -> [i32; 4] {
        [a + c, b + d, a - c, b - d]
    }
    fn record([a, b, c, d]: [i32; 4]) -> [i32; 4] {
        [a, b, d, c]
    }
    fn weights([a, b, c, d]: [i32; 4]) -> [i32; 2] {
        [a * a + b * b, c * c + d * d]
    }
    let start = hadamard([1, 0, 0, 0]);
    let retained = record(start);
    assert_eq!(weights(start), weights(retained));
    assert_eq!(weights(hadamard(retained)), [2, 2]);
    assert_eq!(weights(hadamard(record(retained))), [4, 0]);
}

#[test]
fn negation_gadget_counts_both_boundaries() {
    // Indices are v, d0, d1, bar, u, w0, w1, z in the archived census.
    let clauses = [
        (0, 1, 3),
        (0, 4, 5),
        (0, 6, 7),
        (1, 4, 6),
        (1, 5, 7),
        (2, 4, 7),
        (2, 5, 6),
    ];
    let mut counts = [[0; 2]; 2];
    for word in 0..256usize {
        let bit = |j: usize| (word >> j) & 1;
        if clauses
            .iter()
            .all(|&(a, b, c)| bit(a) != bit(b) || bit(b) != bit(c))
        {
            counts[bit(0)][bit(3)] += 1;
        }
    }
    assert_eq!(counts, [[0, 5], [5, 0]]);
}

#[test]
fn packet_control_retains_successor_and_can_lose_the_old_mark() {
    // Columns are (outcome, successor, source was marked) in the four-row proposal.
    // Outcomes: halt, advance, stay. Successor codes: haltedBlank, runningBlank.
    let rows = [(0, 0, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1)];
    let next = rows.map(|(report, state, _)| (report, state));
    let marks = rows.map(|(report, _, mark)| (report, mark));
    assert_eq!(TaskCodebook::from_states(&next).capacity(), 1);
    assert_eq!(TaskCodebook::from_states(&marks).capacity(), 2);
    assert_eq!(
        TaskCodebook::from_states(&[marks[0], marks[2]]).capacity(),
        1
    );
}

#[test]
fn acceptable_outputs_need_a_menu_hitting_every_state() {
    // An input mask lists which of three answers work for that state. All states share a report.
    fn by_encoders(masks: &[usize], tags: usize) -> bool {
        (0..tags.pow(masks.len() as u32)).any(|mut assignment| {
            let mut common = vec![7; tags];
            for &mask in masks {
                common[assignment % tags] &= mask;
                assignment /= tags;
            }
            common.into_iter().all(|m| m != 0)
        })
    }
    for length in 0..=3 {
        for mut code in 0..8usize.pow(length) {
            let masks: Vec<_> = (0..length)
                .map(|_| {
                    let mask = code % 8;
                    code /= 8;
                    mask
                })
                .collect();
            for tags in 0..=3usize {
                let hit = (0..8usize).any(|menu| {
                    menu.count_ones() as usize <= tags && masks.iter().all(|mask| mask & menu != 0)
                });
                assert_eq!(by_encoders(&masks, tags), hit);
            }
        }
    }
    let pair_only = [0b011, 0b110, 0b101];
    assert!(!by_encoders(&pair_only, 1));
    assert!(by_encoders(&pair_only, 2));
}
