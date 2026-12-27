use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidTransitionTable;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FiberCollision {
    pub update: usize,
    pub left: usize,
    pub right: usize,
}

pub(crate) fn validate_updates(
    state_count: usize,
    updates: &[Vec<usize>],
) -> Result<(), InvalidTransitionTable> {
    if updates
        .iter()
        .any(|row| row.len() != state_count || row.iter().any(|&state| state >= state_count))
    {
        return Err(InvalidTransitionTable);
    }
    Ok(())
}

/// Check whether every update preserves equality of reports.
/// States index `reports`, and each update row is a total map on those states.
/// A returned collision is witnessed by the singleton word containing its update.
pub fn first_fiber_collision<R: Eq + Hash>(
    reports: &[R],
    updates: &[Vec<usize>],
) -> Result<Option<FiberCollision>, InvalidTransitionTable> {
    validate_updates(reports.len(), updates)?;

    for (update, row) in updates.iter().enumerate() {
        let mut representatives = HashMap::new();
        for (right, report) in reports.iter().enumerate() {
            match representatives.entry(report) {
                Entry::Vacant(entry) => {
                    entry.insert(right);
                }
                Entry::Occupied(entry) => {
                    let left = *entry.get();
                    if reports[row[left]] != reports[row[right]] {
                        return Ok(Some(FiberCollision {
                            update,
                            left,
                            right,
                        }));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Assign each state a class of equal reports under every finite update word.
///
/// Update rows must be total maps on the states indexed by `reports`. Class IDs
/// are assigned consecutively in the order their first states occur.
pub fn future_partition<R: Eq + Hash>(
    reports: &[R],
    updates: &[Vec<usize>],
) -> Result<Vec<usize>, InvalidTransitionTable> {
    validate_updates(reports.len(), updates)?;
    let mut by_report = HashMap::new();
    let mut classes: Vec<_> = reports
        .iter()
        .map(|report| {
            let next_id = by_report.len();
            *by_report.entry(report).or_insert(next_id)
        })
        .collect();

    loop {
        let mut by_signature = HashMap::new();
        let refined: Vec<_> = classes
            .iter()
            .enumerate()
            .map(|(state, &class)| {
                let successors: Vec<_> = updates.iter().map(|row| classes[row[state]]).collect();
                let next_id = by_signature.len();
                *by_signature.entry((class, successors)).or_insert(next_id)
            })
            .collect();
        if refined == classes {
            return Ok(classes);
        }
        classes = refined;
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DistinguishingWordError {
    InvalidTransitionTable,
    StateOutOfRange { state: usize },
}

type StatePair = (usize, usize);

/// Find a shortest word of action indices that produces different final reports.
///
/// Returns an empty word when the reports already differ, and `None` when
/// every word gives equal reports. Every action must be total on the carrier.
pub fn shortest_distinguishing_word<R: Eq>(
    reports: &[R],
    updates: &[Vec<usize>],
    left: usize,
    right: usize,
) -> Result<Option<Vec<usize>>, DistinguishingWordError> {
    validate_updates(reports.len(), updates)
        .map_err(|_| DistinguishingWordError::InvalidTransitionTable)?;
    for state in [left, right] {
        if state >= reports.len() {
            return Err(DistinguishingWordError::StateOutOfRange { state });
        }
    }

    let start = (left, right);
    let mut queue = VecDeque::from([start]);
    let mut predecessors: HashMap<StatePair, Option<(StatePair, usize)>> =
        HashMap::from([(start, None)]);
    while let Some(pair @ (left, right)) = queue.pop_front() {
        if reports[left] != reports[right] {
            let mut word = Vec::new();
            let mut current = pair;
            while let Some((parent, action)) = predecessors[&current] {
                word.push(action);
                current = parent;
            }
            word.reverse();
            return Ok(Some(word));
        }
        for (action, row) in updates.iter().enumerate() {
            let successor = (row[left], row[right]);
            if let Entry::Vacant(entry) = predecessors.entry(successor) {
                entry.insert(Some((pair, action)));
                queue.push_back(successor);
            }
        }
    }
    Ok(None)
}
