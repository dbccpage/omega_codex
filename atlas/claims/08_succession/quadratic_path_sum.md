# DER-347 · The middle sum for the quadratic cost

The cost of two steps from `x0` through `x` to `x2` is
`a ((x - x0)^2 + (x2 - x)^2)`, with integer `a` and integer ends. The phase
of a cost is a power of a supplied element `z` whose `n`-th power is one,
in the supplied amplitude carrier of OWE-118.

If some integer `v` makes `n` divide `2a(2v - 1)`, the sum of the phases
over the `n` middle configurations equals the phase of
`a (2v^2 - 2v + 1) (x2 - x0)^2` times a sum that does not contain the ends.
For odd `n = 2h + 1` the factor in front is the phase of
`a (h + 1) (x2 - x0)^2`, where `h + 1` is the inverse of 2. For `n = 2` it
is the phase of the direct step.

With `n = 4` and `a = 1` no such `v` exists. The Gaussian-integer Lean fixture
fixes `x0 = 0`: the sum is 0 for `x2` in `[0, 2]` and `4i` for `x2` in `[1, 3]`.
Rust checks the parity pattern on all 16 pairs of endpoint residues in `0..4`.
At `n = 3` over the Eisenstein
integers the end-free factor is `-1 - 2w`, which is not zero.

No statement says that a path is stationary, and no limit is stated here.

- [DAG JSON, node DER-347](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/08_succession/der_347_quadratic_middle_sum.md).
- Lean [`WitnessedDifference.QuadraticPathSum`](../../../lean4/WitnessedDifference/QuadraticPathSum.lean): `quadratic_middle_sum_general`, `quadratic_middle_sum`, `two_units_middle_sum`, `four_units_no_shift`, `four_units_middle_sum`, `three_units_factor`, with axioms within `propext` and `Quot.sound` in the [receipt](../../../docs/wdp_quadratic_path_sum_verification.json).
- Rust [`spine_succession` tests of `quadratic_path_sum`](../../../code/rust/src/spine/succession/quadratic_path_sum.rs) check finite instances in the integer group ring of the cyclic group for `n` up to 12, and the solvability of the hypothesis for `n` up to 24.
- Page with sources, readings and limits: [docs/wdp_quadratic_path_sum.md](../../../docs/wdp_quadratic_path_sum.md).
