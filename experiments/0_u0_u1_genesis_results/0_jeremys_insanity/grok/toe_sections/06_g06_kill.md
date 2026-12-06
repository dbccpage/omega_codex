# G06

AuthorityEffect: None. Packet verdict: KILL. This section records the mismatch. It adopts neither reading and does not repair the packet.

`team_1_primitive/TEAM_VERDICT.md` line 12 and `team_1_primitive/proposals/G06/arbiter.md` line 1 close G06 because prose and Lean do not state the same fact. There is no developer reply closing the gap. `Witness.lean` has no `sorry`, `Classical.choice`, or custom axiom, and it does not claim a wall. The kill is the mismatch, not an obstruction kept as a theorem.

Prose and math use `D x y = x` and count a result as zero exactly when it is `false`. On that sheet, `false` is zero against both `false` and `true`, and `true` against `false` is not zero (`prose.md` lines 7–9; `math.md` lines 5–11).

Lean and Python use inequality: `compare x y = x != y`, with the same zero test on `false`. On that sheet, `false` against `false` is zero, and `false` against `true` is not (`Witness.lean` lines 6–23; `example.py` lines 1–15). Opposition describes that inequality sheet and says the written comparison does not exhibit zero against both alternatives (`opposition.md` lines 1–11).

Those are different facts. The inequality sheet does not show the left-input table, and the left-input table does not show the inequality theorem. Neither reading is a statement of this note. This section does not choose a comparison, rewrite one sheet onto the other, or turn the kill into a positive theorem.

The two sheets never supplied one shared list of terms. Kernel axioms are not Terms. This draft does not discharge O01–O05, OWE-4264, DER-9304, Tsirelson attainment, Born uniqueness, institutional standing, or a cosmological handover.
