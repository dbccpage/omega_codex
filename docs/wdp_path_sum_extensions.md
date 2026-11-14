# Path sums under reindexing, gauge changes, and quadratic costs

This slice follows [DER-344](wdp_path_sum.md) at `580fe8588dc1fadb775b9b5ad1c1b2f0d58951a7`.
It takes the supplied amplitude carrier [OWE-118], the list of middle configurations,
and the kernel of DER-344. The first four targets apply to arbitrary path lengths.
The last three follow the quadratic-cost question left by DER-344.

| Target | Lean theorem | Result |
| --- | --- | --- |
| 1. Configuration order | `amp_perm` | Permuting the list preserves the amplitude and keeps every multiplicity. |
| 2. Relabelling | `amp_relabel` | Mapping the list and transporting kernel entries preserves amplitude. The map may identify configurations if the target kernel agrees on the image and each list occurrence is retained. |
| 3. Gauge covariance | `amp_gauge_covariant` | Replacing each step weight by `g(x) K(x,y) gi(y)` changes the whole amplitude by the same endpoint factors. The hypothesis is `gi(x) g(x) = 1` at every configuration. The products keep their order. |
| 4. Zero-weight pruning | `amp_prune_zero_incoming` | Removing middle configurations with zero incoming kernel entries preserves amplitude. Endpoints still range over the original type. |
| 5. Odd-period stationary midpoint | `odd_midpoint_exists_unique_mod` | For period `N = 2k+1`, the first-variation equation `2m = a+b mod N` has exactly one residue. One representative is `(k+1)(a+b)`. |
| 6. Odd-period quadratic composition | `odd_quadratic_path_sum` | For the full residue list, the two-step amplitude is the phase at the stationary midpoint times the same sum of phases of `2y²` for every endpoint pair. The supplied phase must complete a full turn after N steps. |
| 7. Period-four obstruction | `fourth_period_obstruction` | With phase `i`, endpoints `0,1` have no stationary midpoint. The two-step amplitudes for `0,0` and `0,1` are `0` and `4i` respectively, so no single Gaussian integer times the direct kernel gives the composed kernel. |

For target 6, completing the square changes the two-step action by a multiple of
`N` plus `2(x-m)²`. Multiplicativity of powers extracts the stationary phase.
Translation through the complete list of residues leaves the remaining sum unchanged.
The prefactor is unevaluated. Its value, the choice of a phase carrier, and
the comparison with a continuum propagator remain separate questions.

Lean checks seven public theorems in [PathSumExtensions.lean](../lean4/WitnessedDifference/PathSumExtensions.lean).
The [receipt](../dag/derivations/integration/lean_receipts/wdp_path_sum_extensions_verification.json) records the axiom dependencies.
The [Rust spine tests](../code/rust/tests/spine/succession.rs) use all 16 two-state sign
kernels for permutation, relabelling, and sign gauges. They check pruning with repeated
list entries and an empty filtered list. Every bounded amplitude fixture must evaluate
successfully; matching refusals do not count as agreement. For every odd period
through 37 they compare exact counts of phase exponents over all pairs of signed
endpoints in `[-N,N)`.
They also evaluate the fourth-period Gaussian amplitudes.
