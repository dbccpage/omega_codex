# The path sum on finite paths and its composition law (where action first appears, slice 4)

Node DER-344. Lean module `WitnessedDifference.PathSum`
(`fm/lean/Math/WitnessedDifference/PathSum.lean`, 15 theorems, receipt
`dag/derivations/08_succession/evidence/lean_receipts/wdp_path_sum_verification.json`). Rust mirror
`code/rust/math/information_theory/succession/path_sum.rs`. Spine rung 3 (Succession).

Tags used on this page: Witnessed (a Lean statement, checked in core Lean 4.33.0),
Derived (follows from witnessed statements by a written step), Supplied (taken as input).

## The question

Item 5 of the study: the amplitude is the sum of phases over paths with fixed ends, and
summing over the middle configuration composes amplitudes exactly. The question is what
must be supplied for that sentence to be a theorem on the paths the chain already has.

## Supplied

- The DAG records the rule for adding weights of different paths as `OWE-118`
  (`path_amplitude_carrier`). `AmpCarrier` extends `PhaseCarrier` (DER-343) with
  associative, commutative addition with zero as identity. The product distributes
  over addition on both sides, and zero annihilates the product on both sides.
- The supplied list `cfg` gives the allowed middle configurations. Repeated entries
  contribute with multiplicity. The full step relation supplies the paths, and a zero
  kernel entry removes the corresponding step's contribution.
- The one-step amplitude `K`. With `K x y = pow z (cost x y)` the per-step cost of
  DER-343 is behind it (admission `S5_additive_cost_target`).

## Statements

| Statement | Lean name | Tag |
|---|---|---|
| A sum over a list respects equality, joined lists, mapped lists and `flatMap`; factors move in and out on either side; two sums may be exchanged | `sum_congr`, `sum_append`, `sum_map`, `sum_flatMap`, `mul_sum`, `sum_mul`, `sum_add`, `sum_zero`, `sum_swap` | Witnessed |
| `amp (m + n + 1) a b` is the sum over `x` in `cfg` of `amp m a x * amp n x b` | `amp_compose` | Witnessed |
| `amp n a b` is the sum over all lists `w` of `n` middle configurations of the weight of the path `through a w b` | `amp_eq_sum_over_paths` | Witnessed |
| With a phase kernel the weight of a path is its phase in the sense of DER-343 | `pathWeight_is_phase` | Witnessed |
| Signs on `[0, 1]`, squared-difference cost: the middle sum is twice the sign of the direct step for all four pairs of ends | `sign_two_step` | Witnessed |
| Signs on `[0, 1]`: the sums of `(-1)^(y*y)` and of `(-1)^y` are zero | `sign_single_sum_zero`, `sign_linear_cancels` | Witnessed |

`amp 0 a b = K a b`: the index counts middle configurations, so no identity kernel and no
decidable equality of configurations is needed.

## Readings (not Lean statements)

- `amp` as a propagator and `amp_compose` as the composition law of a path integral.
- `cfg` as the set of configurations at one instant.

## A correction that these fixtures settle only at the sign

The study's first table said the quadratic sum over a middle configuration is never zero.
A note supplied by the requester corrected this: the single sum of `zeta^(y^2)` over
`Z/N` is zero when `N` is 2 modulo 4. `sign_single_sum_zero` is the case `N = 2`.
`sign_two_step` shows that the sum over one middle configuration with cost
`(x - a)^2 + (b - x)^2` is nevertheless not zero at `N = 2`: each term has the parity
of `a + b`, so every term is the sign of the direct step. The Rust mirror finds the same
on 3, 4 and 6 configurations. What is missing at `N = 2` is an inverse of 2, without
which "the action of the path through the midpoint" has no meaning. The statement for
odd `N` is not made here.

## Prior nodes used or compared

- DER-343: `PhaseCarrier`, `pow`, `pathPhase`, `intPhases` (imported).
- TFQ-0550: `FinitePath` (imported through DER-343); the sum is over these paths on the
  full step relation.
- TFQ-0615 `amp`: a walk amplitude over a fixed phase with no full turn. Compared, not imported.
- DER-175 `nontrivial_sum_zero`: cancellation of a nontrivial character sum. Compared, not imported.

## Finite check

`cargo test --manifest-path code/rust/Cargo.toml --test spine_succession path_sum`
runs six finite mirror tests and an input-validation regression. The Rust
mirror returns `None` for invalid kernels, invalid indices, or arithmetic outside
`i128`. The explicit enumeration also checks its word counts and allocations.

| Test | Range |
|---|---|
| `composition_is_exact_on_two_configurations` | all 625 kernels with entries in {-2, -1, 0, 1, 3}; lists `[0, 1]`, `[1, 1, 0]`, `[1]`; `m, n` at most 3; all ends: 120000 cases |
| `composition_and_path_sum_on_three_sign_configurations` | all 512 sign kernels on three configurations; path sum for `n` at most 4 |
| `amplitude_is_the_sum_over_paths` | all 625 kernels on two configurations, `n` at most 5; `2^n` paths |
| `all_ones_kernel_counts_paths` | the kernel of ones on three configurations gives `3^n` |
| `sign_fixtures` | the three Lean fixtures |
| `sign_middle_sum_on_larger_sets` | signs with squared-difference cost on 2, 3, 4 and 6 configurations. The middle sum is the number of configurations times the direct sign. |
| `path_sum_rejects_invalid_input_and_overflow` | invalid kernels and indices, overflowing products and sums, word count bounds, and repeated list entries |

A mirror on finite instances, not a proof.

## Mutations

`code/rust/checks/checks_g09/tests/test_path_sum_mutations.rs`: 14 one-place changes of a
statement or definition, each of which must fail to compile, with the unchanged file as
control. None removes a hypothesis by name.

## What this does not show

- No root of one other than `-1` is constructed. The ring for larger `n` stays owed (OWE-49).
- The composition law for the quadratic cost at odd `n`, with the phase of the stationary
  action and a factor that does not depend on the ends, is not stated; nor is its failure
  at `n = 4`. The follow-up supplies the finite results in [DER-345](wdp_path_sum_extensions.md).
- No stationarity, no conserved count, no limit.
- Nothing says that amplitudes should add, which carrier is right, or that any cost is a
  physical action.
