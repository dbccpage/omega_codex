# DER-9315

Ninth-state quotient for the thirteenth seed.

DER-9300 already records the finite readings on the eleventh, twelfth, and thirteenth carriers. This node does not repeat those readings as a new finite-reading claim.

Gap clauses:

- The registered witness is `quotient_pairs` in `fm/lean/WitnessedDifference/H3DischargeThirteenth.lean`. It separates `0 r 1` from `0 s 1` after the coarser sum. `rSide` is multiplicity 1 with `r` at `(0, 1)` and 0 with `s`. `sSide` is the exchange. They are not equal as pairs, and their coarser images are equal. `fm/lean/WitnessedDifference/H3AccountThirteenth.lean` is not a DAG node and not a Lake root. The statement here is the pair half of the quotient.
- The ninth-state quotient had no live home. Witness: that module, and `code/rust/checks/checks_g10/src/h3_discharge_thirteenth.rs`. `canonicalNinth` is the lesser term-swap of the coarser sum. Both states meet at `⟨0, 0, 1, 0⟩`. The Rust check uses the same tables and the same writing `[0, 0, 1, 0]`. The test call is `code/rust/checks/checks_g10/tests/h3_discharge_thirteenth.rs`.

`coarse_swap` records that exchanging the relations keeps the coarser sum on this carrier. Source of that fact: pin `lean4/Thirteenth/Rename.lean` `coarse_swap`. `Cell4.ext` is the cell-wise equality used there.

Task: name one canonical writing of `0 r 1` and `0 s 1` after the coarser sum.
Comparison class: two-term multiplicity states, quotiented by the sum of the two relations and by the swap of the two terms.
Cost measure: the coarser sum at each ordered pair. Both states have sum 1 at `(0, 1)` and 0 on the other three cells. The canonical writing moves that 1 to `(1, 0)`.

Assumptions: two terms; the rewritings used here are the identity and the swap of those two terms; multiplicities are natural numbers.

Intended result: one canonical writing for both states, with the pairs still distinct.

Checks: `lean` on `H3DischargeThirteenth.lean` exited 0. `rustc --test` on the thirteenth source exited 0, and the one test passed.

Theorems: `Cell4.ext`, `coarse_swap`, `quotient_pairs`.
Axioms: none.

Unresolved questions: none for these two clauses.

full_recovery_honest: yes

Open clauses: none

Source pin: https://github.com/dbccpage/H3V7N5QF commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
