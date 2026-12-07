# Guarded update invariant

Fix a decidable invariant $I$ on states and an update proposal $F(a,s)$ for each action $a$ and state $s$. The guarded step returns $F(a,s)$ when it satisfies $I$ and retains $s$ otherwise. If $I(s)$ holds, either branch ends with an admissible state. Induction on a finite action word then gives $I$ at its end. Applying this result to any prefix gives preservation at every prefix.

[ReportFibers.lean](../../../lean4/ReportFibers.lean) checks both branches, finite-run preservation, and the Boolean-pair instance from [Theorem 5 of the archived monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/relational_reasoning_and_rsi_impossibility_monograph.md#4-enforced-updates-recall-and-safety). The Boolean rule admits every pair except $(\mathrm{true},\mathrm{true})$. A proposal of that pair leaves the prior pair in place, and all finite request sequences from $(\mathrm{false},\mathrm{false})$ preserve admissibility. All five declarations report no axiom dependencies.

The [Rust runner](../../../code/rust/src/guarded_updates.rs) checks the initial state before evaluating a proposal. During the run it computes each proposed state once and commits it only if the same invariant holds. Callers supply the invariant and deterministic proposal functions, and the contract requires them to leave the current state unchanged while deciding on a proposal. The proof applies to declared state transitions that pass through the guard.

The [Rust tests](../../../code/rust/tests/guarded_updates.rs) exercise the Boolean example and check that an invalid initial state triggers no proposal. They compare final states over all 729 ordered two-action transition tables on three states, eight invariant subsets, three starting states, and 15 words of length at most three. The finite comparison covers $729\times8\times3\times15=262{,}440$ inputs.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/ReportFibers.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
