# Exact starting-error limit for bounded interventions

Fix a belief \(B\), an action budget \(n\), and a tick budget \(H\). Use the [per-action enclosure model](../intervention_enclosure_updates/README.md) with strict observation margin \(m\), duration \(d_a\), growth \(g_a\), and an optional fixed reset \(r_{a,b}\) for each reachable answer \(b\). All bounds are nonnegative integers. The target is an exclusive limit \(L(B,n,H)\) such that the feasible starting errors are exactly the integers \(E\) satisfying \(0\le E<L(B,n,H)\).

A fitted answer gives limit \(m\) for all budgets. With zero actions left and no fitted answer, the limit is zero. Otherwise an eligible action starts at \([m-q]_+\), where \(q=g_ad_a\) and \([x]_+=\max(0,x)\). This enforces safety at completion before any reset. For each reachable answer, let \(L_b=L(B_{a,b},n-1,H-d_a)\).

- Without a reset, \(E+q<L_b\) is equivalent to \(E<[L_b-q]_+\). Intersect with this interval by taking the smaller limit.
- With a reset \(r_{a,b}\), the branch accepts the same starting errors when \(r_{a,b}<L_b\). Otherwise its limit is zero.

An unreachable answer adds no constraint. An action that is forbidden anywhere in the belief or costs more than \(H\) has limit zero. Maximizing over actions takes the union of the intervals, with limit zero for an empty choice. The recursion terminates as the action budget falls, including for zero-duration actions.

The [Lean proof](../../../lean4/InterventionPlanning.lean) establishes each branch calculation, then proves by induction on \(n\) that the formula is equivalent to the per-action feasibility judgment. That judgment is equivalent to the existence of a valid tree. The proof assumes a complete finite action list and correct Boolean tests for leaf fit, permission, and reachability. A positive limit gives the attained maximum \(L-1\).

The [Rust implementation](../../../code/rust/src/intervention_planning.rs) uses arbitrary-precision integers and memoizes by belief, remaining actions, and remaining ticks. It skips a candidate's remaining branches once its limit cannot exceed the current best, because each branch can only decrease it. The existing point solver still constructs a plan for any accepted error. In the preparation fixture, six ticks and two actions give maximum starting error seven. Starting at eight reaches margin ten before the reset. The [tests](../../../code/rust/tests/intervention_planning.rs) also compare the limit with point search across 9,984 parameter combinations and check the strict boundary with a 257-bit bound.

Run the repository verifier from the root.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
