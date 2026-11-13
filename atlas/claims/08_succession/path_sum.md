# DER-344 · The path sum on finite paths and its composition law

Amplitudes of different paths are added. That rule is supplied: it is the
addition of a carrier in which step amplitudes multiply and the product
distributes over the sum. A listed set of configurations and an amplitude
for one step are supplied too.

The amplitude between two configurations with `n` middle configurations
is defined by summing over the middle configurations one at a time. It
equals the sum, over all paths between the two ends with `n` middle
configurations, of the product of the step amplitudes along the path.
When the step amplitude is the unit phase raised to a cost, that product
is the phase of the path. Cutting at one middle configuration and
summing over it is exact, for every carrier of this kind, whether or not
its product commutes.

On two configurations with signs and the squared difference as cost, the
sum over the middle configuration is twice the sign of the direct step,
for all four pairs of ends. It does not cancel.

No root of one beyond the sign, no stationarity and no limit is stated here.

- [DAG JSON, node DER-344](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/08_succession/der_344_path_sum_composition.md).
- Lean [`WitnessedDifference.PathSum`](../../../lean4/WitnessedDifference/PathSum.lean): `amp_compose`, `amp_eq_sum_over_paths`, `pathWeight_is_phase`, `sign_two_step`, with axioms within `propext` and `Quot.sound` in the [receipt](../../../docs/wdp_path_sum_verification.json).
- Rust [`spine_succession` tests of `path_sum`](../../../code/rust/src/spine/succession/path_sum.rs) check the same statements on all 625 integer kernels with entries in {-2, -1, 0, 1, 3} on two configurations and all 512 sign kernels on three, in exact integers.
- Page with sources, readings and limits: [docs/wdp_path_sum.md](../../../docs/wdp_path_sum.md).
