# DER-343 · Action on finite paths: pairing, additivity and phase

A path is a list of steps between configurations, and a cost assigns a
number to each step. The action of a path is the sum of its step costs.
The step relation and the cost are supplied.

Three things hold for every such cost. Relabelling the configurations
moves paths forward and costs back, and the total does not change; it
does change if the cost is left where it was. Any value on paths that is
zero on empty paths and adds when paths are joined is the action of its
own one-step values, so a per-step cost is the only form an additive
count can take. A phase is a product of step phases in a supplied carrier,
and it equals the unit phase raised to the action; joining paths
multiplies phases, and when `n` units make a full turn the phase reads
the action modulo `n` only.

Over the integers the only unit phases with a full turn are `1` and `-1`,
so the sign of a path (even or odd action) is the one phase the integers
supply. Any other root of one needs a carrier that is an input.

No sum over paths, no stationarity and no limit is stated here.

- [DAG JSON, node DER-343](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/08_succession/der_343_path_action_pairing_additivity_phase.md).
- Lean [`WitnessedDifference.PathAction`](../../../lean4/WitnessedDifference/PathAction.lean): `pairing_invariant`, `additive_is_action`, `pathPhase_eq_pow_action`, `phase_of_action_mod`, `sign_of_path`, `int_turn_is_sign`, with axioms within `propext` and `Quot.sound` in the [receipt](../../../docs/wdp_path_action_verification.json).
- Rust [`spine_succession` tests of `path_action`](../../../code/rust/src/spine/succession/path_action.rs) check the same statements on every step relation on three points and every cost table over 0..2 on two points, in exact integers.
- Page with sources, readings and limits: [docs/wdp_path_action.md](../../../docs/wdp_path_action.md).
