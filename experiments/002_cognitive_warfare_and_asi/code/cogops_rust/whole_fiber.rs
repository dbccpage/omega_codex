use std::collections::HashSet;
use std::hash::Hash;

/// A report is accepted exactly when no supplied state with that report is incorrect.
/// Reports outside the supplied image satisfy this predicate vacuously.
pub fn whole_fiber_acceptance<R: Eq + Hash>(
    states: impl IntoIterator<Item = (R, bool)>,
) -> impl Fn(&R) -> bool {
    let rejected: HashSet<_> = states
        .into_iter()
        .filter_map(|(report, correct)| (!correct).then_some(report))
        .collect();
    move |report| !rejected.contains(report)
}
