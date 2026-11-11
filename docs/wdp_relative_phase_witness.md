# Relative phase as a witness (slice P1)

Module: `lean4/WitnessedDifference/RelativePhaseWitness.lean`, DAG node DER-173.
Receipt: `docs/wdp_relative_phase_witness_verification.json` (12 theorems; axioms used are
`propext` and `Quot.sound` only).
Finite check: `scripts/check_relative_phase_witness.py`, label FINITE_COMPUTATION.

This is slice P1 of the study "Three action principles, one witness?" (2026-11-11). The
study compared three programmes: quantum Hamilton-Jacobi dynamics, the Barbour-Smolin
relational variety, and the finite obstruction calculus of this repository. Its finding
was negative on a shared functional and positive on one narrower point: the holonomy of
a cycle is the datum that both the interference readouts and the quotient cost depend on.
P1 records that narrower point as integer statements. It says nothing about variety.

## Reading (imported, not derived)

Two alternatives carry Gaussian-integer amplitudes `z1`, `z2`. Amplitudes of alternatives
add, and a readout is a squared modulus. Under that reading:

| name | integer | reading |
|---|---|---|
| `weights` | `(|z1|^2, |z2|^2)` | the two branch densities |
| `mix` | `|z1 + z2|^2` | intensity with both alternatives open |
| `quad` | `|z1 + i z2|^2` | the same after a quarter turn of the second amplitude |
| `relCos`, `relSin` | real and imaginary part of `conj z1 * z2` | relative phase data |

The Lean statements are identities and decoder statements over `Int`. The reading is not
a hypothesis of any theorem and no theorem is about a physical system.

## Statements

Two alternatives.

1. `weights_do_not_determine_mix`: there is no decoder from `weights` to `mix`. Data:
   `(1, 1)` and `(1, -1)`, weights `(1, 1)` both, `mix` 4 and 0.
2. `weights_and_mix_do_not_determine_quad`: there is no decoder from `(weights, mix)` to
   `quad`. Data: `(3 + 4i, 5)` and `(3 - 4i, 5)`, weights `(25, 25)`, `mix` 80 both,
   `quad` 90 and 10.
3. `interference_law`: `mix = w1 + w2 + 2 relCos` for every pair.
4. `quadrature_law`: `quad = w1 + w2 - 2 relSin` for every pair.
5. `three_readouts_decode_relative_phase`: a decoder from `(weights, mix, quad)` to
   `(2 relCos, 2 relSin)` exists.

One cycle (two parallel edges, read as the 2-cycle with claims `x1`, `-x2`).

6. `two_cycle_hol`: the holonomy is `x1 - x2`.
7. `two_edge_minimum`: the unit-weight repair cost has minimum `|x1 - x2|`. This is the
   existing `CycleL1Minimum.cycle_unit_minimum` at `k = 2`.

Two independent cycles (three parallel edges, phases in sixths of a turn).

8. `three_edge_phi_A`: for the triple `(0, 0, 2)`, every repair of every whole-turn lift
   costs at least 2, and 2 is attained.
9. `three_edge_phi_B`: the same for `(0, 1, 2)`.
10. `three_path_intensities`: `|u1 + u2 + u3|^2` is 3 for the first triple and 4 for the
    second.
11. `equal_cost_different_intensity`: 8, 9 and 10 in one statement.

Support.

12. `sixthRoot_table`: the table of sixth roots of unity used in 10 has period 6, is the
    list of powers of its entry 1, has entry 3 equal to `-1`, and every entry has norm 1.
    This was not in the approved list of eleven. It is there so that statement 10 is
    about sixth roots of unity and not about an unexplained table.

## What the statements say together

- On two alternatives the three readouts are complete for the relative phase data
  (statement 5) and no two of the first two suffice (statements 1 and 2).
- The repair cost of the corresponding cycle is `|x1 - x2|` (statement 7). It is even in
  the holonomy, so it does not see the sign that `relSin` sees.
- On two independent cycles the repair cost does not determine the intensity
  (statement 11).

## Task, comparison class, cost measure

Task: bring all edge residuals to zero by one potential difference. Comparison class:
every integer potential difference and every lift of each phase by a whole number of turns
(three edges), or every integer potential on the 2-cycle (two edges). Cost measure: the
unweighted sum of absolute residuals.

## Admissions

- `S0_lean_core_host`: Lean 4.33 core as host logic.
- `S5_additive_cost_target`: the cost is the additive sum of absolute residuals.
- Chosen carriers: Gaussian-integer pairs; Eisenstein integers as pairs with norm
  `a^2 - a b + b^2`.
- Chosen readouts: `weights`, `mix` (existing), `quad` (new).
- Supplied data: the four pairs and the two triples above.
- Imported reading: the section "Reading" above.

## Not shown

- Any statement for angles outside the finite grids.
- That rational or real potentials do no better than integer potentials.
- That the cost with one orientation bit determines the class on one cycle. The study has
  a written argument; it is not a theorem of this module.
- Anything about a continuum equation, a quantum potential, a variational principle, or
  an experiment. The quotient cost is not called an action.
- Anything about the relational variety.

## Prior statements

`theory_of_finite_quantum_mechanics` at revision
`fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`, file `lean4/DerivationDagQMClosure.lean`:
`ds_qm063_holonomy_coherent_intensity_and_gauge_invariance` (an interference law) and
`ds_qm060_061_phase_fiber_and_interference_non_descent` (two-path non-descent). They are
cited, not imported; no text was copied.

## Reproduce

```
lake build WitnessedDifference.RelativePhaseWitness
python3 scripts/check_primitive_difference.py --module WitnessedDifference.RelativePhaseWitness --verify-receipt
python3 scripts/check_relative_phase_witness.py
python3 -m unittest tests.test_check_relative_phase_witness
OMEGA_TEST_LEAN_MUTATIONS=1 python3 -m unittest tests.test_relative_phase_witness_mutations
```

The mutation test compiles the unmutated source first, then 20 false variants; each
variant must fail to compile.
