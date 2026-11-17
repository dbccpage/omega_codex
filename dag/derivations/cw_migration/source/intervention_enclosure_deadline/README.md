# Earliest feasible deadline for bounded interventions

Fix a belief \(B\), a starting error \(E\), a maximum action count \(n\), and a tick ceiling \(H\) in the [per-action enclosure model](../intervention_enclosure_updates/README.md). Let \(F(t)\) mean that some valid tree fits within \(t\) ticks. Feasibility is monotone because the same tree remains valid when supplied more time. Its action count, reachable branches and enclosure values are preserved. The [starting-error limit](../intervention_enclosure_threshold/README.md) gives the exact test \(F(t)\iff E<L(B,n,t)\).

If \(F(H)\) fails, all deadlines at most \(H\) fail. Otherwise bisect \([0,H]\). In a current interval \([\ell,h]\), the upper endpoint is feasible and every tick below \(\ell\) is infeasible. For \(m=\ell+\lfloor(h-\ell)/2\rfloor\), replace \(h\) by \(m\) if \(F(m)\) holds. If \(F(m)\) fails, every deadline at most \(m\) fails, so replace \(\ell\) by \(m+1\). Each iteration decreases the interval width. When the endpoints coincide, the common tick \(T\) is the earliest feasible deadline.

For verification, replay a tree at its reported worst elapsed cost \(T\). At zero this suffices. At positive \(T\), check \(E\ge L(B,n,T-1)\). Monotonicity excludes every smaller tick. A plan found at the first feasible deadline spends exactly \(T\) ticks on its longest supported branch. A strictly lower replayed cost would make an earlier deadline feasible.

[Lean](../../../lean4/InterventionPlanning.lean) proves time monotonicity, rejection at the ceiling, the adjacent-deadline criterion, and correctness of bisection and its application to enclosed trees. The [Rust solver](../../../code/rust/src/intervention_planning.rs) shares threshold results across deadline probes, constructs one tree at the minimum deadline, and offers separate replay and optimality verification. Its arithmetic uses the difference of the endpoints before adding the midpoint offset, including when the supplied ceiling is the maximum machine tick value.

The [Rust tests](../../../code/rust/tests/intervention_planning.rs) compare bisection with linear deadline scans using the point solver over 462 inputs. They also replay a zero-duration action, check a six-tick reset plan with the maximum machine horizon, reject a valid but slower five-tick plan when two ticks suffice, and reject a forged cost. Run the full verifier from the repository root.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
