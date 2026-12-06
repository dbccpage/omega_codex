# Review 09 — Authorization, finite records, reading path, and U0 decision memory

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `authorization_incompleteness` (`README.md`, and the manuscript’s question as that README states it), `finite_record_controls` (`README.md`), `reading_path` (`00` through `06`, including each file’s statement or opening comparison), and `u0_decision_memory` (`README.md`, `replay.py`). The chain does not re-execute the Rust recorder, the Lean finite-record proofs, or the archive replay. No separate lane transcript is attached.

## Review

`authorization_incompleteness` asks whether a report carries the bit a contract needs. The concrete pair is `haltedBlank` and `haltedMarked`, both with control report `stay`. If the contract accepts only a blank cell, the report does not decide both runs. On the supplied policy the packet can verify and the terminal stays `open`. A co-located checker that receives the needed bit can decide the finite model. A checker that receives only the collapsed report cannot. A language-wide no-decider needs a validity-preserving reduction into the proposal encoding and evidence that the decision lies in the allowed class. Those terms are not in the finite pair.

`finite_record_controls` states three separate experiments. Of 64 two-bit linear systems, the least reading width is 0 for 16 systems, 1 for 24, and 2 for 24. Two readings predict the next bit by `r2 = det(T)·r0 + tr(T)·r1` over the field with two elements. The swap-and-read-low-bit pair `00` and `10` shares the reading 0 and splits on the next bit. The tensor example separates two tensors that share cut ranks `(4,4,4)` by a coordinate slice. The recorder states a minimum: with `C` cells and `w` fresh writes, resets are at least `max(0, w - C)`, and returning to empty takes `w` resets. Deriving the two-bit carrier from U0 remains open in that README.

`reading_path/00_who_is_in_scope.md` states that one occupant per bit holds exactly when the index covers the carrier. Record B adds an unindexed occupant with report false and keeps every indexed reading. `01_one_report_two_futures.md` is the two filing sheets: the same joint “no,” the same next keep by Liv, and different joint answers once Tom’s line is uncovered. `02_whose_answer_reached_me.md` is the grip, the quiet bypass, and the motor. `03_when_two_endings_agree.md` says supplied links between chart ends are three questions. `04_one_repair_for_every_completion.md` states that a deterministic minimum-edit policy from a report exists exactly when every attained report has one edit optimal for all its completions. The three-team table has pairwise intersections and an empty triple intersection. The stated minimum, for a constant report on that table, is one additional tag value. `05_what_survives_a_loop.md` states that the sign product on a loop survives frame changes, and that choosing which edge to flip can cost more than the product. `06_what_the_model_supplies.md` states that one phase space can carry different motions, and that one set of tetrahedron lengths can sit in neighborhoods with different angle deficits.

`u0_decision_memory` points at the archive study and keeps `receipt.json`, `reference_review.json`, and `consultations.json` as original bytes. `replay.py` runs the archive replay. The sixteen-row split used in review 06 is that study’s finding-versus-write obstruction. This folder does not recompute the archive.

## Development

The chain develops the shared report obstruction and stops. `static_obstruction` is the blank-versus-marked shape and the two-sheet shape: one report, two demands, no decoder. `constant_report_does_not_resolve` is the same fact for the identity demand on `Bool` under a constant `Unit` report (`resolves_blocks_constant_report_on_bool`). `verified_label_split` is the decision-memory form of that obstruction on the sixteen histories. The census, the reset floor, the tensor slice, the chart-end criteria, the loop product, and the tetrahedron deficits are not declarations in the copied Lean file. They stay unmatched.

## Opposition

The inference “a verified control report decides the halted tape” is blocked by `haltedBlank` and `haltedMarked`.

The inference “one reading predicts the next bit of every two-bit linear system” is blocked by the 24 systems whose least width is 2, and by the explicit pair `00` and `10` under swap-and-read-low-bit.

The inference “pairwise agreement on a minimum edit yields one policy” is blocked by the three-team table: `{a,b} ∩ {b,c} ∩ {a,c}` is empty. Task: choose one edit for every completion of one report. Comparison class: deterministic policies that may add tag values on this three-row table. Cost measure: additional tag values beyond the single report. The stated minimum is one additional value. The chain does not match it, because the copied Lean file has no declaration of that policy theorem.

The inference “indexed readings tell who is in scope” is blocked by record B.

Task for the recorder floor, left open rather than matched: perform `w` fresh writes on `C` cells. Comparison class: legal sequences of fills and resets. Cost measure: number of resets. Lower bound: `max(0, w - C)` to finish with occupied cells, and `w` to finish empty. Five writes on two cells can end occupied after three resets. That bound is the README’s bound. It is not a copied Lean declaration.

## Arbitration

- Kept, and matched: a collapsed report does not decide two different demands (`Obstruction`, `not_eliminable_of_obstruction`, `resolves_blocks_constant_report_on_bool`).
- Kept, and not matched: the 16/24/24 reading census, the reset floor, the tensor slice, the scope biconditional, the three-team edit minimum of one extra tag, the loop sign product, and the tetrahedron-deficit split. Each stays on its own terms in its source.
- Rejected: a terminal authorization, a whole-language no-decider, or a derivation of the two-bit carrier from the mark, read off the finite pair or the census.
- Still open: the reduction and decision-class terms for authorization; coverage of the carrier from the parties rather than from an index; a commuting repair policy for every completion; the U0-to-record derivation.
