# Born Presentation Bridge and Mermin-Peres Contextuality Obstruction (`DER-12410`)

## Source and Scope

- Lean module: `fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean` (`WitnessedDifference.BornPresentationBridge`, receipt `dag/derivations/06_wdp/evidence/lean_receipts/wdp_born_presentation_bridge_verification.json`).
- Rust kernel and check: `code/rust/math/information_theory/information/born_presentation_bridge.rs`, `code/rust/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`.

## Results Checked on Terms

1. **Presentation map vs phase retention**:
   - On `Z[i] = Z x Z`, the quadratic readout `bornWeight(a1, a2) = a1^2 + a2^2` satisfies `bornWeight(a + b) + bornWeight(a - b) = 2 (bornWeight a + bornWeight b)` (`born_parseval_h2`) and quarter-turn invariance (`born_quarter_turn_invariant`), matching the `c = 2` isotropic selector of `DER-12310` on quarter-turn terms.
   - Single-step phase erasure loses future interference: `(1, 0)` and `(-1, 0)` have identical Born weight `1`, yet pairing each with `(1, 0)` under `H_2` yields `(4, 0)` vs `(0, 4)` (`phase_erasure_loses_next_step`), so `L_1` Born weights are a non-injective readout of the `Z[i]` amplitude state rather than a state isomorphism.
2. **Mermin-Peres `3 x 3` contextuality obstruction on `Z[i]^4`**:
   - Nine `4 x 4` matrices over `Z[i]` are Hermitian involutions (`mp_hermitian`, `mp_involution`), commute pairwise within every row and column (`mp_rows_commute`, `mp_cols_commute`), multiply to `+I` along all three rows and the first two columns, and multiply to `-I` along the third column (`mp_row_col_products`).
   - No context-independent `{+1, -1}` value assignment satisfies all six commuting-context product equations (`no_noncontextual_value_map`).

## Claim Hygiene Summary

1. **What it supports**: Exact `c = 2` Parseval accounting for the `|z|^2` readout on `Z[i]`, a concrete two-state refutation of reversible evolution on phase-erased Born weights alone, and a finite `Z[i]^4` contextuality obstruction against global `{+1, -1}` value tables.
2. **What it does not support**: A claim that `L_1` probability tables without signed/complex phase carry multi-step interferometric updates, or an unconditional derivation of operational sampling frequencies without observer-coupling terms.
3. **Narrowest defensible claim**: All 14 theorems in `WitnessedDifference.BornPresentationBridge` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_gaussian_born_and_ladder` checks all 9 matrices and all 512 `{+1, -1}` assignments.
4. **Next test needed**: Connect the `Z[i]^4` Mermin-Peres context family to the `DER-13011` contextual-claim refusal gate on multi-observer measurement transcripts.
