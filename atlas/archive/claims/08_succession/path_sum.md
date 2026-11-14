# DER-344 · The path sum on finite paths and its composition law

The sum adds the weights of different paths under the supplied carrier laws
recorded in OWE-118. Step weights multiply, path weights add, and the product
distributes over addition on both sides. The construction also takes a list of
middle configurations and a one-step amplitude.

The amplitude between two configurations with `n` middle configurations
is defined by summing over the middle configurations one at a time. It
equals the sum of the step-amplitude products over all paths generated
by words of length `n` drawn from the list. Repeated list entries count
with multiplicity.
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
- Rust [`spine_succession` tests of `path_sum`](../../../code/rust/src/spine/succession/path_sum.rs) check finite instances with 625 integer kernels on two configurations and 512 sign kernels on three, within the declared length bounds.
- Page with sources, readings and limits: [docs/wdp_path_sum.md](../../../docs/wdp_path_sum.md).
