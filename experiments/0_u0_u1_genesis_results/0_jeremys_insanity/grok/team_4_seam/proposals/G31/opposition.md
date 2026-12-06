# Opposition to G31

Reader 2. AuthorityEffect: None. This note tries to break the G31 packet as assigned in `grok/team_4_seam/BRIEF.md`, line 9: two carriers, one report, opposite decisions, no function from the report to the decision, exhibited by a two-row table. It does not close the packet.

## Attack on the finite table

Assume the rows the brief requires:

| carrier | report | decision |
| --- | --- | --- |
| \(x_0\) | \(r\) | \(d_0\) |
| \(x_1\) | \(r\) | \(d_1\) |

with \(d_0 \neq d_1\). The attack claims a decoder anyway: set \(d(r) = d_0\), and declare the second row a duplicate, a bookkeeping slip, or a value off the image.

The attack fails. Both carriers are in the table, so both reports are in the image. One value \(r\) cannot be sent to two decisions. That is the same obstruction as `equal_report_opposite_decision_no_decoder` (`fm/lean/WitnessedDifference/ProposalAdmissionBridge.lean`, lines 42–54), specialized to two points. Post-processing the report by any function of \(r\) alone still sees one input (`postprocessing_cannot_restore_decision`, lines 56–61). The finite refusal stands if the packet states only this table.

A second attack says the table is vacuous unless a representative section is supplied, because `factorization_iff_fiber_constancy` (lines 25–40 of the same file) uses a representative. That hypothesis is for the equivalence between factorization and fiber constancy. The negative direction used here does not need it: from a decoder one still gets equal decisions, contradicting \(d_0 \neq d_1\). Dropping the representative does not restore a decoder.

## Upgrade the packet must not carry

The break that succeeds is any cosmological, institutional, or homological upgrade of the same two rows.

- Cosmological. The table does not start from `<>`, does not produce parties, and does not hand a finite refusal to a universe. `grok_passes_0-4_results.md`, line 143, keeps parties, metric, scale, and aeon crossover off the E-08 boundary. G40 kills that title on this table. If G31’s prose or Lean name says handover, cosmos, origin, or black wall, that sentence is the broken part.
- Institutional. Agreement of reports is not authority. `witnessed_difference_programme.md`, lines 4219–4225, says unanimous observer reports do not create authority, and that a descent result must not become a governance claim. The table has no jurisdiction and no standing bit. `ProposalAdmissionBridge.lean`, lines 1–5, already withholds physical truth, provenance, and authority from this model.
- Homological. Nothing in the two rows is a cycle, a face, a coboundary, or a rank. The triangle arithmetic of G33 and the cell count of G34 are different sheets. Pasting a Betti pair or a degree onto “no decoder” identifies counters G39 keeps apart and repeats the charter’s ban on a new wall theorem in primitive vocabulary (`grok/CHARTER.md`, lines 39–40).

The primitive modules do not supply blue and red carriers (`grok_passes_0-4_results.md`, lines 11–13). Calling the shared report `black` and the two decisions `blue` and `red` adds three terms the brief did not give. That paint is an upgrade, not a second row.

## What this opposition does not break

It does not break the two-row refusal, the inequality of the two decisions, or a Python assertion that constructs the two rows and fails a search for a one-valued decoder. It does not ask for Mathlib, `sorry`, or `Classical.choice`. It does not ask anyone to edit `DifferenceVocabulary.lean`.

If the packet is only the table, the finite claim survives and the upgrades stay out. If the packet contains any of the three upgrades, strike those sentences. They are not on the terms of the two rows.
