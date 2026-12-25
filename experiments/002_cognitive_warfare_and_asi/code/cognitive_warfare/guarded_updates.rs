/// Execute a finite word from a state satisfying the caller's invariant.
///
/// Returns `None` for an invalid initial state, before proposing any update.
/// A rejected proposal leaves the current state in place. Both callbacks
/// must act as deterministic functions, without mutating the current state
/// indirectly or changing the meaning of the invariant during the run.
pub fn guarded_run<S, A>(
    mut state: S,
    word: &[A],
    step: impl Fn(&A, &S) -> S,
    safe: impl Fn(&S) -> bool,
) -> Option<S> {
    if !safe(&state) {
        return None;
    }
    for action in word {
        let proposed = step(action, &state);
        if safe(&proposed) {
            state = proposed;
        }
    }
    Some(state)
}
