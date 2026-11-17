use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::hash::Hash;

/// Return the ordered concatenation if equal labels have equal values in it.
/// Duplicate rows are retained. Neither input is mutated.
pub fn append_checked<O: Eq + Hash + Clone, Y: Eq + Clone>(
    old: &[(O, Y)],
    fresh: &[(O, Y)],
) -> Option<Vec<(O, Y)>> {
    let mut by_label = HashMap::new();
    for (label, value) in old.iter().chain(fresh) {
        match by_label.entry(label) {
            Entry::Vacant(entry) => {
                entry.insert(value);
            }
            Entry::Occupied(entry) if *entry.get() != value => return None,
            Entry::Occupied(_) => {}
        }
    }
    Some(old.iter().chain(fresh).cloned().collect())
}

/// Return the candidate if the requested label occurs and every matching row agrees.
pub fn recall_checked<'a, O: Eq, Y: Eq>(
    rows: &[(O, Y)],
    label: &O,
    candidate: &'a Y,
) -> Option<&'a Y> {
    let mut found = false;
    for (key, value) in rows {
        if key == label {
            if value != candidate {
                return None;
            }
            found = true;
        }
    }
    found.then_some(candidate)
}
