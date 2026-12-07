# Intervention planning with per-action error enclosures

The [single-window intervention result](../intervention_correction_window/README.md) assumes one enclosure applies throughout a plan. Paper 001 permits a new initial bound after correction when the bound is independently justified. This construction uses that allowance locally. A state of the search records a belief \(B\), remaining action count \(n\), remaining elapsed ticks \(H\), and current error bound \(E\).

Each action has duration bound \(d_a\), nonnegative growth bound \(g_a\), and an optional certified post-action bound \(R_{a,b}\) for each answer \(b\). Let \(m\) be the strict observation margin. An action is eligible only if it is permitted throughout \(B\), there is an action remaining, \(d_a\le H\), and
\[
E+g_a d_a < m .
\]
This checks the enclosure through completion before any reset. For every tick \(k\le d_a\), the earlier enclosure \(E+g_a k\) is at most that endpoint. The update for each reachable answer is
\[
(E',H',n')=(R_{a,b}\ \text{if supplied, otherwise }E+g_a d_a,\ H-d_a,\ n-1).
\]
A supplied post-action bound must cover every supported successor of that answer. The next node checks \(E'<m\), including at a leaf. No bound is inferred from the mere fact that an action completed.

An answer node is valid when its current bound is strictly below the margin and its output fits the belief. Otherwise a plan requires one eligible action and a valid continuation for every reachable answer. Induction on the remaining action count gives equivalence between this recurrence and a finite valid tree. With the same supplied table, a lower initial error and more available ticks preserve the validity of the same tree: the endpoint bound is monotone, and a fixed reset gives the same child bound. The action count also ensures termination for actions that consume zero ticks.

The [Rust search](../../../code/rust/src/intervention_planning.rs) returns the first feasible tree and its worst elapsed duration. It memoizes failed combinations of belief, action count, tick budget and bound. Replay uses the supplied tree and reconstructs each reachable successor and enclosure without running the search. This is a sufficient guarantee for the supplied per-action enclosures and model. It leaves whether those enclosures describe a physical system to the evidence establishing them.

The preparation fixture starts at error five below margin ten. A two-tick action grows the error to seven and then certifies a bound of one. A four-tick follow-up with growth two finishes at bound nine. Without the reset, the follow-up bound would be fifteen. Starting at eight also makes the preparation itself fail at equality before the reset. A second fixture checks that all reachable completion bounds satisfy the margin, even if duration is zero. [Tests](../../../code/rust/tests/intervention_planning.rs). [Lean](../../../lean4/InterventionPlanning.lean) checks the within-action inequality, update monotonicity, whole-tree monotonicity, and recurrence equivalence.
