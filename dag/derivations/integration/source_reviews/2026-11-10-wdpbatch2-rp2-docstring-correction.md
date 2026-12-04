# WdpBatch2: correction of the RP^2 right-inverse docstring (LGGR / PFP / CW integration, wave B, slice B12)

Date: 2026-11-10. Scope: one docstring and one new theorem in `fm/lean/Math/WitnessedDifference/WdpBatch2.lean`, the regenerated receipt `docs/wdp_batch2_verification.json`, and the `statement` and theorem lists of node TFQ-0549 in `dag/derivation_dag.json`. No earlier theorem statement, status, bucket or edge was changed.

Source of the finding: the wave A text review (`research/reviews/2026-11-10-legacy-lggr-pfp-cw-text-corrections.md`, section TFQ-0549), which recorded the false reading in the node text and deferred the Lean edit because it changes the receipt hash.

## What was wrong

The docstring of `rp2_delta1_double_right_inverse` read the decided table identity `rp2Delta1Table * rp2DoubleRightInvTable = 2 * I_10` as "full row rank `rank_Int δ¹ = 10` and `H²(RP²; Int) = 0`", with a right inverse `(1/2) * rp2DoubleRightInvTable` "over `Int`", and concluded that "every 2-cochain over `Int` is exact". The matrix `(1/2) R` is not an integer matrix. The identity gives a right inverse over the rationals only. Over `Int` it gives that twice every integer 2-cochain is a coboundary. The standard value of `H²(RP²; Int)` is `Z/2`, not `0`.

## What changed

1. Docstring of `rp2_delta1_double_right_inverse`: now says what the identity gives (rational right inverse, rational rank 10, every rational 2-cochain exact; over `Int` only that `2 * e_j` is `δ¹` of column `j`), that it does not give `H²(RP²; Int) = 0`, and that `Z/2` is the standard value and is not derived in the module. It also says that the identification of the table with a triangulation of `RP²` is by construction of the data and is not stated as a theorem. The theorem statement is unchanged.

2. One new theorem, `rp2_single_triangle_not_integer_coboundary (h : Fin 15 → Int)`, with two conjuncts:
   - the sum over the 10 triangles of `(δ¹ h)(t)`, computed from `rp2Delta1Table`, equals `rp2TotalBoundary h`;
   - no integer 1-cochain `h` has `δ¹ h` equal to the single-triangle indicator `e₀` on the 10 triangles.

   Before this theorem `rp2TotalBoundary` was a hand-written expression that no statement tied to the table, so `rp2_no_integral_repair_for_single_triangle` was a statement about that expression only. The wave A note recorded this gap. With column 0 of the decided identity, `2 * e₀` is an integer coboundary while `e₀` is not.

3. Node TFQ-0549: the correction paragraph of the statement now describes the corrected docstring and the new theorem, and both theorem lists of the node gain the new name (27 names).

4. Legacy counterpart, cited in the node text as the plan asks: `proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120:workflows/tasks/certified_challenges/c019_h2_obstruction_extension/CHALLENGE.md`, section 3, mode Z, with the case `judge_packet/cases/base_z_rp2_obstructed_01.json`. Mode Z certifies an integral obstruction by a modulus `m >= 2` and an integer chain `Z` with `∂₂Z ≡ 0 (mod m)` and `⟨B, Z⟩ ≢ 0 (mod m)`. The module's pair `rp2_column_sum_even` and `rp2_single_triangle_not_integer_coboundary` is that certificate with `m = 2`, `Z` the sum of the ten triangles and `B = e₀`. The legacy text gives `H²(RP²; Z) = Z/2` by citation (Hatcher 2002), not by derivation.

## What is still not derived

That `H²(RP²; Int)` is exactly `Z/2`, that is, that the class of `e₀` generates the cokernel of `δ¹`. The module has the two facts above (a class of order dividing 2 that is not zero) and no cokernel computation. The reviewer checked by an independent Smith normal form computation that the table has invariant factors `1` (nine times) and `2`, which agrees with `Z/2`; that computation is not part of the repository's Lean.

Not edited, observed by the reviewer: the docstring of `rp2_column_sum_even` says each column sum is "an even integer in {-2, 0, 2}" while the theorem states only that it is even. This predates the slice and is outside its scope.

Not edited: the derivation paper `dag/derivations/06_wdp/tfq_0549_wdp_degree_k_torsion_balance.md`, which mirrors the older node text and lists a subset of the theorems.

## Checks

- `python3 scripts/check_primitive_difference.py --module WitnessedDifference.WdpBatch2 --receipt docs/wdp_batch2_verification.json`, then `--verify-receipt`: 27 theorems, the new theorem depends on `propext` and `Quot.sound` only; no other receipt hashes this file.
- The file keeps CRLF line endings.
- Independent review (a reviewer that did not write the change, given the module, the legacy sources and the node text): no break. It confirmed that `R` is an integer matrix, that `table * R = 2 * I_10`, that the column sums are twice the coefficients of `rp2TotalBoundary`, that the table is the coboundary matrix of the standard 6-vertex triangulation, and that exactly one theorem was added. Its wording points on the docstring were applied.
