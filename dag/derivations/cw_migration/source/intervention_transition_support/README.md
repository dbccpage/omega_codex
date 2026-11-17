# Intervention planning with multiple possible successors

Extend the [deterministic intervention model](../action_dependent_query_planning/README.md) by declaring a finite set \(D(a,s)\subseteq S\times\{\mathrm{false},\mathrm{true}\}\) for each action and state. The set represents possible successor states and observations. Permission requires nonempty support \(D(a,s)\) in every state of the current belief \(B\). Given an observed answer \(b\), the next belief is
\[
B_{a,b}=\{s':\exists s\in B,\ (s',b)\in D(a,s)\}.
\]
The model plans against every supported outcome of each action. It admits both answers from a single state and several successor states with the same answer. Duplicate entries have the same meaning as a single entry.

For a singleton support the permission and successor conditions agree with the deterministic model. The bounded recurrence, closed-refusal theorem and exact cost-label theorem all use the same generalized successor condition. The Rust solvers compile each state/action entry to a pair of masks and merge them by union for the states in the current belief. The bounded planner, horizon-independent search, and replay checks use those shared masks.

Suppose \(D_{\rm small}(a,s)\subseteq D_{\rm large}(a,s)\) and their nonempty entries coincide. If a plan is feasible in the larger support, the same action choice where needed remains allowed in the smaller support. Each new successor belief is included in its corresponding larger belief, so induction preserves the same action and cost bounds. A branch that becomes unreachable can be removed. The argument also permits shrinking the initial belief. Consequently a closed refusal on the smaller support rules out every finite plan on the larger support. This implication requires the permission condition because enlarging an empty support can introduce a newly allowed action.

In the focused fixture, an action costing two gives the same answer in every possible state. A narrow support then leaves only state 2, so the leaf can report its exact value. An expanded support leaves states 2 and 3. The leaf fails replay there, and the least cost rises to seven because a separating follow-up is needed. Removing that follow-up yields a verified closed refusal. A second fixture admits both answers from one initial state, and replay checks both children.

[Lean](../../../lean4/InterventionPlanning.lean) checks the deterministic support embedding, preservation of bounded feasibility under restriction, and transfer of closed refusal under expansion. [Rust](../../../code/rust/src/intervention_planning.rs) generalizes the existing entry points to supported transitions. [Tests](../../../code/rust/tests/intervention_planning.rs) verify repeated entries, multiple successors on one answer, two answers from one state, invalid successors, exact cost increases, and refusal replay.
