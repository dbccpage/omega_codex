use std::collections::{hash_map::Entry, HashMap, HashSet};
use std::hash::Hash;

pub struct JointObservation<A, B> {
    pub left: A,
    pub right: B,
    pub refused: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JointStop {
    Refusal { tick: usize },
    Repeat { first: usize, tick: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReportOutsideCarrier {
    pub tick: usize,
}

/// Find the first refusal or repeated joint report in a supplied finite prefix.
/// A refusal takes priority when both conditions occur at the same tick.
/// Every processed observation, including the stopping tick, must be in the carriers.
pub fn first_joint_stop<A: Eq + Hash, B: Eq + Hash>(
    left: &[A],
    right: &[B],
    observations: &[JointObservation<A, B>],
) -> Result<Option<JointStop>, ReportOutsideCarrier> {
    let left: HashSet<_> = left.iter().collect();
    let right: HashSet<_> = right.iter().collect();
    let mut seen = HashMap::new();
    for (tick, observation) in observations.iter().enumerate() {
        if !left.contains(&observation.left) || !right.contains(&observation.right) {
            return Err(ReportOutsideCarrier { tick });
        }
        if observation.refused {
            return Ok(Some(JointStop::Refusal { tick }));
        }
        match seen.entry((&observation.left, &observation.right)) {
            Entry::Occupied(entry) => {
                return Ok(Some(JointStop::Repeat {
                    first: *entry.get(),
                    tick,
                }));
            }
            Entry::Vacant(entry) => {
                entry.insert(tick);
            }
        }
    }
    Ok(None)
}

/// Verify a reported stopping tick, including carrier membership and absence
/// of any earlier trigger. Observations after the reported stop are unused.
pub fn verify_joint_stop<A: Eq + Hash, B: Eq + Hash>(
    left: &[A],
    right: &[B],
    observations: &[JointObservation<A, B>],
    stop: JointStop,
) -> bool {
    let (JointStop::Refusal { tick } | JointStop::Repeat { tick, .. }) = stop;
    let Some(current) = observations.get(tick) else {
        return false;
    };
    let witness_valid = match stop {
        JointStop::Refusal { .. } => current.refused,
        JointStop::Repeat { first, .. } => {
            !current.refused
                && first < tick
                && observations[first].left == current.left
                && observations[first].right == current.right
        }
    };
    if !witness_valid {
        return false;
    }
    let left: HashSet<_> = left.iter().collect();
    let right: HashSet<_> = right.iter().collect();
    let in_carrier =
        |entry: &JointObservation<A, B>| left.contains(&entry.left) && right.contains(&entry.right);
    let mut seen = HashSet::new();
    in_carrier(current)
        && observations[..tick].iter().all(|entry| {
            in_carrier(entry) && !entry.refused && seen.insert((&entry.left, &entry.right))
        })
}
