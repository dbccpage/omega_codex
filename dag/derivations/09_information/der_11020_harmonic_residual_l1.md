# DER-11020. The balanced residual against the least L1 residual

Discharges OWE-3464.

## §1. Statement

An integer claim `ω` sits on the edges of a directed graph. A vertex potential `u` repairs it;
the residual on an edge `a → b` is `ω - (u b - u a)`.

- **Balanced.** At every vertex the residual flowing in equals the residual flowing out. This is
  the residual usually called harmonic.
- **Cost.** The sum of the absolute values of the residual, with unit weights.

Checked in `fm/lean/Math/Analysis/HarmonicResidualL1.lean` (core only, no imports, axioms
within propext and Quot.sound, 15 theorems), for every integer scale `c`:

| Graph and claim | Balanced residual | Its cost | Least cost over every potential |
| --- | --- | --- | --- |
| 3-cycle `0 → 1 → 2 → 0`, claim `(3c, 0, 0)` | `(c, c, c)` | `3·|c|` | `3·|c|` |
| Two triangles on the shared edge `0 → 1`, claim `4c` on that edge | `(2c, c, c, c, c)` | `6·|c|` | `4·|c|` |

| Theorem | Content |
| --- | --- |
| `tri_harmonic_residual`, `tri_harmonic_balanced` | the potential `(0, 2c, c)` leaves `(c, c, c)`, which is balanced |
| `tri_balanced_unique` | a balanced residual of `(3c, 0, 0)` is `(c, c, c)`, whatever the potential |
| `tri_lower_bound`, `tri_harmonic_cost`, `tri_harmonic_is_l1_minimal` | every potential costs at least `3·|c|`, and the balanced residual costs exactly that |
| `two_harmonic_residual`, `two_harmonic_balanced`, `two_balanced_unique` | the same three facts for `(2c, c, c, c, c)` |
| `two_lower_bound`, `two_attained` | every potential costs at least `4·|c|`; the zero potential costs exactly that |
| `two_harmonic_cost`, `two_harmonic_not_l1_minimal` | the balanced residual costs `6·|c|`, strictly more when `c ≠ 0` |
| `two_no_balanced_minimiser` | for `c ≠ 0` no balanced residual reaches the least cost |
| `legacy_fixture_values` | the legacy numbers: 3 on the 3-cycle; 6 against 4 on the two triangles |

## §2. What the two fixtures show

On one cycle, spreading the claim evenly costs the same as leaving it on one edge: each costs the
size of the circulation. On two cycles through one edge, leaving the claim on the shared edge
pays once for both cycles. The balanced residual spreads it over five edges and pays for each
cycle separately, so it costs half as much again.

DER-114 gives the least cost on a single cycle of any length. This node adds the comparison with
the balanced residual, and the first graph where the two part.

## §3. Minimum: task, comparison class, cost measure

- **Task.** Repair the integer edge claim by a vertex potential.
- **Comparison class.** Every integer potential.
- **Cost measure.** The sum of absolute residuals with unit weights.

The values are `3·|c|` and `4·|c|` on the two fixtures. Nothing is stated for other graphs,
other claims or other weights.

## §4. Rust check

`code/rust/math/information_theory/information/harmonic_residual_l1.rs` holds residual, balance and cost for a
graph given as an edge list. `code/rust/checks/checks_g07/tests/test_harmonic_residual_l1.rs`
(5 tests), for every `c` in `-3..=3`:

- compares the least cost found by search over potentials with entries in `-13..=13` with
  `3·|c|` and `4·|c|`;
- compares the cost of the balanced residual with `3·|c|` and `6·|c|`;
- finds every balanced residual in the box and compares the set with the single residual named
  in Lean.

`code/rust/checks/checks_g09/tests/test_harmonic_residual_l1_mutations.rs` holds seven statement
mutations of the Lean module that fail to compile.

## §5. What is not carried

- **Least squares.** The legacy file calls the balanced residual the least-squares
  representative. That the balanced residual has the least sum of squares is the energy identity
  of DER-199 (`split_energy`). It is not restated here.
- **The legacy solver.** The legacy file used a network-simplex solver and an exact dual check.
  Neither is carried. The lower bounds here are closed by `omega` on the two fixtures.
- **The legacy load bounds.** The formulas `e7a_lower_bound` and `e7_upper_bound` of the legacy
  file have no stated task or class and are not carried, as the source review advised.

## §6. Provenance

The claim is the row `phi1_d_sel.rs` of
`dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g3.md`,
registered as OWE-3464 by the claim intake of 2026-11-16. The legacy fixtures were the claim 3 on
the 3-cycle and a claim on the shared edge of two triangles; the scale `c` is added here. No
legacy code is copied.

Admissions: `S0_lean_core_host`.
