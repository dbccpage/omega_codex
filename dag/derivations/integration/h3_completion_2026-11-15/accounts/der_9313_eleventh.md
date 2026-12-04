# DER-9313

Discharge of the eleventh remainder. The finite readings already recorded for this carrier stay on the earlier node and are not restated here.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Sources: `lean4/Eleventh/Rename.lean` (`determinesRel_swap`, `determines_swap`, `Step11.swap`); `paper/eleventh/paper.md` (a coarser writing writes together every pair the first writes together, and possibly more; letter renaming sends a writing to one class); `fm/lean/Math/WitnessedDifference/Descent.lean` (read for a name of this seed; none found).

Lean: `fm/lean/WitnessedDifference/H3DischargeEleventh.lean`, namespace `WitnessedDifference.H3DischargeEleventh`.

Rust: `code/rust/checks/checks_g10/src/h3_discharge_eleventh.rs`.

Test source: `code/rust/checks/checks_g10/tests/h3_discharge_eleventh.rs`, calling `checks_g10::h3_discharge_eleventh`.

## Gap clauses

1. An `r` collision separated from `s`. Witness: `collision_r_not_s` on `twoBetween` with the one-letter writing. `r` is not determined. `s` is.
2. `Rename.lean` has a live home. Witness: `swaps_keep_the_size`, `swap_rel_moves_the_assertion`, `swap_names_moves_the_assertion`. Each swap changes the table and leaves the size at 3.
3. The ninth-state quotient has a live home. In `paper/eleventh/paper.md` a coarser writing is a further collision, and a writing's letter-renaming class is one canonical writing. Witness: `quotient_two_writings` sends `⟨1, 0⟩` and `⟨0, 1⟩` to `⟨0, 1⟩`. `collision_is_coarser` records that the one-letter writing is coarser than both. `canonical_apart_not_collision` records that this quotient image is not that coarser writing. The two apart writings are one class. The one-letter writing is another class.
4. `TFQ-0593` `Descent.lean` does not name this seed. Witness: that file was read and has no eleventh seed name. This module does not import it. The clause is that absence, not an edit of `Descent.lean`.

`full_recovery_honest`: yes

Open clauses: none

## Task, comparison class, and cost measure

Task: on one two-term state, separate an `r` collision from `s`, keep the size under a swap of the two relations and under a swap of the two names, and send two writings to one canonical writing.

Comparison class: the table `twoBetween`, the relation swap of that table, the name swap of that table, and the writings `⟨1, 0⟩` and `⟨0, 1⟩`.

Cost measure: the size, the term count plus the four stored multiplicities. Both swaps leave that size at 3. The quotient image is one writing.

## Assumptions

Diagonals of the witness are zero and are not stored. Apart letters determine a relation because each stored cell sits in its own letter-pair rectangle. The quotient is first-occurrence letter renaming on two terms. It is not a search of every ninth state, and it does not use `Equiv.Perm`.

## Checks

The Lean file is standalone. The Rust file is std-only. The crate module list was left unchanged, so the integration test was not executed by cargo. The executed Rust check is `rustc --edition 2021 --test` on the std-only source.

## Unresolved

None of the four gap clauses above. The lake root list was left unchanged, so this file is checked by `lean` on the file, not by a lake build.
