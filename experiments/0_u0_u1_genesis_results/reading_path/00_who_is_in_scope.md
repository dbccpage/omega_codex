# 00 · Who is in scope?

<!-- markdownlint-configure-file { "MD013": false } -->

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

The readings and all tests of identity among the indexed occupants agree. The claim “each bit has exactly one occupant in scope” is true in A and false in B. Ask who can supply the one thing the table does not give you: that the index reaches everyone in scope.

**Statement.** For an accepted scope-matched table bound to an actual report, the report has exactly one occupant per bit if and only if the index covers the actual carrier.

**Holds on.** The supplied byte frame, matching scopes, one index per bit in the table, and a supplied map from indices to occupants preserving the reported bits. The displayed records start after those terms are supplied.

**Extends.** The boundary receipt in DER-9148 recognizes the bytes `3C 3E`. DER-9149 checks the table. Carrier coverage is the additional question. [Boundary receipt](../../../dag/derivations/01_pregenesis/owe_05/der_9148_boundary_receipt.md) · [Table check and supplied terms](../../../dag/derivations/01_pregenesis/owe_05/der_9149_receipt_admission.md)

**Counterexample.** The construction works with any accepted table. First use its indices as the carrier. Then add an unindexed occupant with report false. Every old indexed reading and equality stays the same, and the false fiber acquires a second occupant. A pair can cover the first carrier. No pair covers the second, regardless of how its occupants are labelled.

**Proof and receipt.** If the index covers the carrier, every occupant comes from a table entry. The table supplies exactly one entry for each bit, so the carrier has exactly one occupant for each bit. Conversely, take any occupant and read its bit. The corresponding table entry maps to an occupant reporting that same bit. Uniqueness in the actual carrier identifies it with the occupant we started with. The Lean statement is `bound_license_iff_coverage`. The two `no_indexed_observation_*` theorems exclude every decision based only on indexed reports and indexed equalities for their respective claims. The recorded dependencies for these three declarations are `propext` and `Quot.sound`. [Current proof module](../../../fm/lean/WitnessedDifference/OccurrenceChartGluing.lean#L36) · [Proof account and recorded Lean checks](../../../dag/derivations/owe_05_occurrence_license/chart_gluing.md#from-the-mark-to-the-carrier)

The occurrence target is resolved when the parties supply a named occasion and both directed performances, and the byte-only reading stays blocked. Jeremy's lines “what was this is now this and that” and “I witness you, and you witness me” guide that supply. Neither party gets to decide from an outside position who was in scope. [First things](../../../dag/derivations/01_pregenesis/owe_05/first_things_scenario.md) · [Occurrence target](../dag/derivations/02_genesis_original_open/owe05_occurrence.md)

Next, hold the scope fixed and ask what a shared report carries into [the two filings](01_one_report_two_futures.md).
