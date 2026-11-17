# State-changing interventions within a correction window

Use the [supported intervention model](../intervention_transition_support/README.md) and the [strict correction window](../correction_window_enclosure/README.md). Assume each action cost bounds its elapsed ticks, including any time to obtain the answer, on every admitted outcome. Assume the observable-error enclosure \(E_0+gt\) applies throughout every admitted trajectory through tick \(H\). The integer observation margin \(m\) is positive only while \(E_0+gt<m\).

If \(E_0\ge m\), the enclosure cannot certify a positive margin at tick zero. Otherwise the valid ticks are exactly those at most the following deadline:
\[
D = \begin{cases}
H, & g=0,\\
\min(H,\lfloor(m-E_0-1)/g\rfloor), & g>0.
\end{cases}
\]
The subtraction of one captures the strict inequality in integer units. A separate bound on the action count controls search and limits the admitted plans.

For any plan valid at cost budget \(D\), check a reachable prefix inductively. A zero-length prefix consumes zero ticks. After a permitted action of cost \(c\), the continuation is valid with remaining budget \(D-c\) on every reached child. The accumulated prefix cost is at most \(c+(D-c)=D\). Since growth is nonnegative, the enclosure also guarantees the strict margin at every earlier tick, including time spent inside an action under the elapsed-time bound. This applies to all supported successors, including outcomes with different answers from the same state.

[Rust](../../../code/rust/src/intervention_planning.rs) shares the deadline calculation with the fixed-world query planner, minimizes worst-case duration subject to the two bounds, and replays the supplied tree and claimed duration without using the search. An exhausted initial margin and absence of a plan within the positive-margin window are distinct results. Neither establishes permanent refusal for the underlying intervention model. The timing interpretation requires a supplied enclosure that remains valid under intervention and that includes elapsed action time.

In the [fixture](../../../code/rust/tests/intervention_planning.rs), the first action takes two ticks and can produce either answer from each initial state. The false branch terminates, while the true branch requires four more ticks. For \(E_0=1\), \(g=2\), and \(m=14\), the longest branch completes at tick six and still fits. At \(m=13\), equality at tick six excludes the plan. The tests also reject a shortened validity horizon, a one-action limit, a forged duration, and omission of the long reachable branch. [Lean](../../../lean4/InterventionPlanning.lean) checks the deadline equivalence, budget bound for all reachable prefixes, and strict-margin preservation.
