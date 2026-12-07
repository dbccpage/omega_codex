# Lifting intervention plans through a state abstraction

Let \(h:S\to T\) map concrete states to abstract states. The models use the same action indices and binary answers. At a concrete state \(s\), require three conditions for any action \(a\) enabled at \(h(s)\). The concrete action is also enabled at \(s\), every concrete outcome \((s',b)\) maps to an abstract outcome \((h(s'),b)\), and the concrete action cost is bounded by the abstract cost. An abstract leaf answer that fits \(h(s)\) must fit \(s\).

If a concrete belief \(B\) maps into an abstract belief \(U\), then its successor after an admitted action and answer \(b\) maps into the corresponding abstract successor. In particular every reachable concrete answer is reachable abstractly. Induct on the action horizon of an abstract feasible tree. A leaf transfers by the fit condition. At a root action, concrete permission follows state by state. Pay its concrete cost, which leaves at least the remaining abstract budget, and apply induction to each concrete child. Restricting the strategy to its reachable concrete branches gives a concrete plan.

For integer target values \(v\) and abstract representatives \(\hat v\), an abstract doubled tolerance \(\hat T\) suffices for concrete tolerance \(T\) when
\[
\hat T+2|v(s)-\hat v(h(s))|\le T
\]
at every state. The triangle inequality bounds the concrete error for the same doubled output by the abstract error plus twice the value distortion.

The [Rust checker](../../../code/rust/src/intervention_planning.rs) checks the state map, a common action table size, a global cost bound per action, enabledness, outcome coverage, and the scalar fit condition before a query. It solves from the image of the initial belief and restricts the resulting tree to concrete branches. The returned cost is recomputed on that concrete tree. Its success certifies a valid concrete plan within the supplied bounds. The solver minimizes abstract worst cost under those bounds. Abstract failure is inconclusive for concrete feasibility, since extra abstract outcomes and conservative costs can prevent an abstract plan.

In the fixture, four concrete states map to three abstract states. The abstract plan charges five and has an additional observation branch, while the concrete strategy uses only its false branch and costs three. The value difference of one is paid by two units of doubled tolerance. A second abstraction adds a conflicting state to the same answer class and thereby refuses a plan the concrete solver can find. Further mutations reject an understated abstract cost, a missing mapped outcome, an abstract action forbidden concretely, and insufficient leaf tolerance.

[Lean](../../../lean4/InterventionPlanning.lean) checks successor coverage, feasibility transfer for arbitrary concrete and abstract types, and the scalar tolerance allowance. [Tests](../../../code/rust/tests/intervention_planning.rs) replay the lifted result against the concrete solver and exercise the distinct sources of abstraction failure. The transition supports and action permissions are supplied by the model.
