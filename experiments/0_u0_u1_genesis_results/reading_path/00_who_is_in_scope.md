# 00 · Who is in scope? (`<>`, `OWE-05` <-> `Beginning.lean`)

<!-- markdownlint-configure-file { "MD013": false } -->

**Canonical Reading Path (`<>` -> `ANA-004-WDP`, stopping at WDP):**
[00. Pre-Genesis & Scope](00_who_is_in_scope.md) -> [01. D/Z, 3-Point Failure, U0, S(n) vs MSS-N](01_one_report_two_futures.md) -> [02. U1 BypassContact & Genesis Runtime](02_whose_answer_reached_me.md) -> [03. Gluing, DER-52 & WDP Transport](03_when_two_endings_agree.md) -> [04. C^0 to C^1+ Cochains & Failed Routes](04_one_repair_for_every_completion.md) -> [05. Loops, Layer8Fda & Replay](05_what_survives_a_loop.md) -> [06. WDP Stop Boundary & Downstream Supplies](06_what_the_model_supplies.md).

Across this path, every transition records: **(1) old report**, **(2) failed demand**, **(3) counterexample exposing failure**, **(4) proposed change (`Terms` stated at first need)**, and **(5) argument that the change works**. Four layers stay strictly separated: formal distinction, structural obstruction, operational specification, and performed witnessing. Available operations stay distinct from performed witnesses, `S(n)` and `MSS-N` stay on separate tracks with `(task, comparison class, cost measure)` on every bound, and the canonical reconstruction stops at [`ANA-004-WDP`](../../../atlas/papers/000_anomalon_cosmos/ANA-004-WDP/CONTENTS.md).

---

Write `<>` on a slip. Read it back. Now give someone this list of readings and ask them how many occupants are in scope.

| Index | Report |
| --- | --- |
| 0 | false |
| 1 | true |

Cover the right side of the next table. Decide whether the first list could have come from either record. Then check.

| Record | Indexed occupants | All occupants and their reports |
| --- | --- | --- |
| A | 0 names $p$, 1 names $q$ | $p$ false, $q$ true |
| B | 0 names $p$, 1 names $q$ | $p$ false, $q$ true, $z$ false |

The readings and all tests of identity among the indexed occupants agree. The claim "each bit has exactly one occupant in scope" is true in A and false in B. Ask who can supply the one thing the table does not give you: that the index reaches everyone in scope.

## Transition 0: From `<>` (`OWE-05`) to `Beginning.lean` (`ANA-000-PREGEN`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Raw two-byte mark frame `markBytes := [0x3C, 0x3E]` (`inscription := "<>"`) recognized by `receive frame = some .mark` (`BoundaryReceipt.receive_exact`). |
| **Failed demand** | Distinguish two endpoints (`P.a != P.b`) and inhabit an irreflexive pointed witnessed relation (`beginningBill P := Irrefl P.r`, `P.w : P.r P.a P.b`) isomorphic in `PtdRel` to `oneOcc` (`Beginning.lean`) and `d2` (`PointedInitiality.lean`). |
| **Counterexample exposing failure** | **Running pair `(x, y)` (Stage 0):** `x = ("<>", Bool, id)` vs `y = ("<>", Unit, const false)`. Both yield identical frame receipt `R(x) = R(y) = some .mark`, while `Bool` admits `Ends Bool` and an irreflexive two-point split (`A(x) = true`) and `Unit` admits no irreflexive inhabited `PtdRel` (`A(y) = false`, `indexed_unit_relation_and_profile_irrefl_obstruction`). Moreover, `inscription_underdetermines_floor` blocks any classifier `String -> Bool` from separating `Bool` from `Unit` on `"<>"`, and dropping `UniqueFibers` on `Bool` (`fun _ => false`) collapses `fun a b => report a = false /\ report b = true` to everywhere-false. |
| **Proposed change (`Terms`)** | Require explicit caller `Terms`: matched scope (`receiptScope = reportScope`), supplied carrier `X : Type`, total readout `report : X -> Bool`, `UniqueFibers report`, and carrier coverage (`forall x, exists i, index i = x`) when binding an indexed table. |
| **Argument that the change works** | Under `Licensed` (`receive frame = some .mark`, `receiptScope = reportScope`, `UniqueFibers report`), `UniqueFibers` supplies distinct witnesses `(a, b)` with `report a = false`, `report b = true`, covering `X` (`licensed_has_unique_occurrence`). Setting `r a b := report a = false /\ report b = true` yields an irreflexive `PtdRel` modeling `beginningBill`, isomorphic via `x |-> cond (report x) T.b T.a` to `oneOcc` and `d2` (`oneOcc_initial`, `oneOcc_iso_d2`), and `bound_license_iff_coverage` equates `Licensed` with carrier coverage for bound tables. |

## Claim Card (`OWE-05` Scope Coverage & Conditional Bridge)

**Statement.** For an accepted scope-matched table bound to an actual report, the report has exactly one occupant per bit if and only if the index covers the actual carrier. Given explicit `Terms` `(frame = [0x3C, 0x3E], receiptScope = reportScope, report : X -> Bool, UniqueFibers report)`, the induced oriented relation on `X` models `beginningBill` and connects to `oneOcc` and `d2`, whereas raw bytes `<>` alone underdetermine both `Ends` and `beginningBill`.

**Holds on.** The supplied byte frame `[0x3C, 0x3E]`, matching scopes (`receiptScope = reportScope`), one index per bit in the table, a supplied map from indices to occupants preserving the reported bits, and (for the conditional bridge) `X : Type`, `report : X -> Bool`, and `UniqueFibers report`. The displayed records start after those `Terms` are supplied.

**Extends.** The boundary receipt in DER-9148 recognizes the bytes `3C 3E` (`BoundaryReceipt.receive_exact`). DER-9149 checks the table (`ReceiptAdmission.Licensed`). Carrier coverage (`bound_license_iff_coverage`) is the additional question for indexed tables, and `ANA-000-PREGEN` houses the Pre-Genesis intake connecting `Licensed` to `Beginning.oneOcc`. [ANA-000-PREGEN](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md) · [Boundary receipt](../../../dag/derivations/01_pregenesis/owe_05/der_9148_boundary_receipt.md) · [Table check and supplied terms](../../../dag/derivations/01_pregenesis/owe_05/der_9149_receipt_admission.md)

**Counterexample.** The construction works with any accepted table. First use its indices as the carrier. Then add an unindexed occupant with report false. Every old indexed reading and equality stays the same, and the false fiber acquires a second occupant. A pair can cover the first carrier. No pair covers the second, regardless of how its occupants are labelled. On raw bytes `<>` alone, `x = ("<>", Bool, id)` vs `y = ("<>", Unit, const false)` share `receive markBytes = some .mark` while `Unit` admits no irreflexive inhabited binary relation (`indexed_unit_relation_and_profile_irrefl_obstruction`).

countermodel: Supplying `frame = [0x3C, 0x3F]` (`"<?"`) fails `receive` (`none`); supplying `frame = [0x3C, 0x3E]` returns `some .mark` on both `x = ("<>", Bool, id)` and `y = ("<>", Unit, const false)` and on both Record A (`{p: false, q: true}`) and Record B (`{p: false, q: true, z: false}`).
obstructs: Inferring `UniqueFibers`, `TwoPointCarrier`, `beginningBill`, or carrier coverage from `receive markBytes = some .mark` or indexed equalities alone.

**Proof and receipt.** If the index covers the carrier, every occupant comes from a table entry. The table supplies exactly one entry for each bit, so the carrier has exactly one occupant for each bit. Conversely, take any occupant and read its bit. The corresponding table entry maps to an occupant reporting that same bit. Uniqueness in the actual carrier identifies it with the occupant we started with. The Lean statements are `bound_license_iff_coverage` and `no_indexed_observation_*` (recorded dependencies `propext` and `Quot.sound`), alongside `receive_exact` (`BoundaryReceipt.lean`), `inscription_underdetermines_floor` (`FirstThings.lean`), `licensed_has_unique_occurrence` (`ReceiptAdmission.lean`), `indexed_unit_relation_and_profile_irrefl_obstruction` (`BridgeObligationReductions.lean`), and `oneOcc_iso_d2` / `beginningBill` (`Beginning.lean`). [Current gluing proof module](../../../fm/lean/AnomalonCosmos/WitnessedDifference/OccurrenceChartGluing.lean#L56) · [BoundaryReceipt.lean](../../../fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean) · [FirstThings.lean](../../../fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean) · [ReceiptAdmission.lean](../../../fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptAdmission.lean) · [BridgeObligationReductions.lean](../../../fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean#L915) · [PointedInitiality.lean](../../../fm/lean/AnomalonCosmos/loose_files/PointedInitiality.lean) · [Beginning.lean](../../../fm/lean/AnomalonCosmos/Beginning.lean) · [Proof account and recorded Lean checks](../../../dag/derivations/owe_05_occurrence_license/chart_gluing.md#from-the-mark-to-the-carrier) · [Finite replay](check_slices.py)

## Status Summary (Stage 0)

- **Preserved:** Exact byte recognition (`receive_exact`), `oneOcc_iso_d2`, `beginningBill` (`Irrefl P.r`) forcing `P.a != P.b`, and the four-layer separation between formal distinction and performed witnessing.
- **Weakened / Scoped:** Bridge from `Licensed` to `beginningBill` and `oneOcc` holds conditionally on supplied `Terms` `(receiptScope = reportScope, X, report, UniqueFibers report)`.
- **Refuted:** Recovering `Ends` from `"<>"` alone (`inscription_underdetermines_floor`), inhabiting an irreflexive relation on `Unit` (`indexed_unit_relation_and_profile_irrefl_obstruction`), or inferring carrier coverage from indexed equalities (`no_indexed_observation_license`).
- **Open:** `OWE-05` — external semantic license supplying `(X, report, UniqueFibers report)` and reciprocal occasion/performances from the inscription `<>` alone remains explicitly `OPEN`. [First things](../../../dag/derivations/01_pregenesis/owe_05/first_things_scenario.md) · [Occurrence target](../../../dag/derivations/02_genesis_original_open/owe05_occurrence.md)

Next, hold the scope fixed and follow `(x, y)` through `(X, D, Z)`, quotient descent, 3-point transitivity failure, `U0` retention, and separate `S(n)` / `MSS-N` bounds in [one report, two futures](01_one_report_two_futures.md).
