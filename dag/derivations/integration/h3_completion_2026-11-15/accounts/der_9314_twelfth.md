# DER-9314

Discharge of the twelfth remainder. The finite readings already recorded for this carrier stay on the earlier node and are not restated here. The six-result count is not restated.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Sources: `lean4/Twelfth/State.lean` (`Recorded`, the tag on a ninth state); `lean4/Twelfth/Rename.lean` (`recordRel_swap`, `recordOf_swap`, `Step12.swap`); `paper/twelfth/paper.md` reading C-M2.

C-M2 was found. The paragraph says: a result is a ninth state together with the identification record of the most recent identification, or no record if none has occurred. The record persists through later non-identify changes and is replaced by a new identification.

Lean: `fm/lean/WitnessedDifference/H3DischargeTwelfth.lean`, namespace `WitnessedDifference.H3DischargeTwelfth`.

Rust: `code/rust/checks/checks_g10/src/h3_discharge_twelfth.rs`.

Test source: `code/rust/checks/checks_g10/tests/h3_discharge_twelfth.rs`, calling `checks_g10::h3_discharge_twelfth`.

## Gap clauses

1. Two undo fixtures. Witness: `fixture_isolated_not_restored` and `fixture_between_not_restored`. `oneIdent` is the tagged one-term state with empty marks. `betweenTagged` is the tagged one-term state whose `r` mark is 1 and whose `s` mark is 0. In each case every finite sequence of the four changes stays tagged, so the run is not the untagged state with the same count and the same marks. `two_fixtures_differ` separates the two fixtures.
2. C-M2 was unstated. It is stated from the paragraph above. `non_identify_keeps_tag` keeps the tag on add-term, add-assertion, and remove. `identify_sets_tag` sets the tag.
3. `Rename.lean` has a live home. Witness: `swap_preserves_tag_inequality` and `both_fixtures_survive_swap`. `swap_between_exchanges_marks` exchanges the two marks of the second fixture and leaves the tag set. `swap_preserves_size` leaves the term count.
4. `State.lean` has a live home. The carrier is `Recorded`: term count, tag, and one mark for each relation. The two fixtures are values of that carrier.

`full_recovery_honest`: yes

Open clauses: none

## Task, comparison class, and cost measure

Task: from each of two tagged recorded states, return to the untagged state with the same term count and the same marks.

Comparison class: finite sequences of the four changes. Identification sets the tag. The other three keep it. The tag is not a fifth change. The rename comparison is the swap of the two marks.

Cost measure: the number of changes. No sequence in this class returns the untagged state. The underlying size used by the swap is the term count, and the swap leaves it.

## Assumptions

The tag is the presence of a record, not the 2×2 list of loop tags. The marks record which relation listed a pair. They do not store outgoing or incoming groups with a third term. Nat subtraction on identify matches the term drop; the non-restoration uses the tag, not that difference.

## Checks

The Lean file is standalone. The Rust file is std-only and checks every sequence of length at most 4 for both fixtures. The Lean statements quantify over every finite list. The crate module list was left unchanged, so the integration test was not executed by cargo. The executed Rust check is `rustc --edition 2021 --test` on the std-only source.

## Unresolved

None of the four gap clauses above. The lake root list was left unchanged, so this file is checked by `lean` on the file, not by a lake build.
