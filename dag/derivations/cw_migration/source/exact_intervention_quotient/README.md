# Exact intervention quotients

Use the [supported intervention model](../intervention_transition_support/README.md) and a state map \(h:S\to T\). Require the same cost for each shared action and an equivalent leaf fit test at \(s\) and \(h(s)\). For every action \(a\), state \(s\), and answer \(b\), require
\[
\{t':(t',b)\in D_T(a,h(s))\}
=
\{h(s'):(s',b)\in D_S(a,s)\}.
\]
This is equality for each concrete source state. An equality checked only after combining different members of a source class could introduce an outcome that an individual member cannot realize.

The equality preserves permission because the pair of answer supports is empty exactly when the concrete pair is empty. For any possible-state belief \(B\), the abstract child after \(a,b\) is exactly the image \(h[B_{a,b}]\). Taking the image commutes with union over the current possible states. An answer is reachable on one side exactly when it is reachable on the other. No assumption that the initial belief contains entire projection classes is needed.

A common leaf fits \(B\) exactly when it fits \(h[B]\). In the action case, permission, reachable branches, and remaining budgets agree. Induction on the horizon therefore gives the same feasibility at each pair of horizon and budget. The minimum worst-case cost over finite plans and permanent refusals follow by quantifying over these pairs.

The [Rust checker](../../../code/rust/src/intervention_planning.rs) specializes leaf agreement to identical mapped values and doubled tolerances. It reuses the one-way abstraction checker and additionally requires exact mapped supports and equal action costs. It solves on the projected initial belief and replays the lifted plan on the concrete belief. The quotient's unrestricted minimum uses its existing optimal-cost certificate solver. A blank cost label on the quotient entails no finite solution for the initial concrete belief.

The [fixture](../../../code/rust/tests/intervention_planning.rs) collapses four states to three. It compares the quotient with concrete planning at three horizons and four budgets over every nonempty initial belief and three tolerances. A second abstract model adds an unreachable outcome to the abstract action. It still passes the one-way abstraction check but fails exact quotient checking. [Lean](../../../lean4/InterventionPlanning.lean) checks exact successor images, permission equivalence, and feasibility equivalence for arbitrary state types.
