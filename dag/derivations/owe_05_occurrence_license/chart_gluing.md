# OWE-05 · What an indexed receipt can tell the parties

**Target 4.** Once a scope-matched table has been accepted and every indexed report agrees with its entry, DER-9149 licenses the intended carrier exactly when the index covers every occupant. Even comparing all indexed bits and every pair of indexed occupants leaves this coverage undecided. This applies to both the licence and the existence of the unordered occurrence itself. [New Lean proofs](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean)

**Target 8.** On a supplied family of two-ended charts, a common filling, a common Boolean readout, and a common partner each have an exact criterion. A four-cycle admits the first two and fails the third. All statements below use the OWE-05 source chain as it stood at revision `6b0eac9d41624dc0a56243e5530582d90eedd016`. [Prior checks and source trace](campaign.md)

## From the mark to the carrier

| Owner | What the terms supply | What follows |
| --- | --- | --- |
| DER-9148 | The boundary hands over a framed byte list. | Exactly `3C 3E` returns the receipt and the presentation event for `<>`. [Receipt](../../../lean4/WitnessedDifference/BoundaryReceipt.lean) |
| DER-9149 | The parties identify the scope, the intended carrier `X`, and its total Boolean report. The indexed form offers a finite list. | The executable check verifies one occupant per bit on `Fin bits.length`. The source assigns completeness and interpretation of the table to the host. [Owner's specification](../01_pregenesis/owe_05/der_9149_receipt_admission.md) · [Checker](../../../lean4/WitnessedDifference/ReceiptAdmission.lean) |
| OWE-02 and DER-58 | A related pair on a supplied carrier, or the distinct empty and nested inscriptions in a supplied syntax. | A distinguished pair or syntax distinction. A third occupant is consistent with the former and the syntax also admits double nesting. [Traced DAG links and countermodels](campaign.md) |
| DER-9150 | For every chart, a licensed report and an executable endpoint per bit, plus any links declared between tagged endpoints. | The chart has a unique local partner. A common locally distinct filling exists exactly when the generated links keep each chart's two poles apart. [Certified pairs](../../../lean4/WitnessedDifference/ReceiptPartnerIncidence.lean) · [Quotient owner](../../../lean4/IncidenceIdentity.lean) |

To transfer the finite check to `X`, supply `index : Fin bits.length → X` and the binding `report (index i) = bits.get i` for every `i`. Under these terms, `bound_license_iff_coverage` proves `Licensed frame receiptScope reportScope report ↔ ∀ x, ∃ i, index i = x`. In the forward direction, take the table index for the bit reported by `x`. Binding puts its occupant in the same actual fiber as `x`. Fiber uniqueness identifies them. The reverse implication uses the existing transfer theorem. [Transfer proof](../../../lean4/WitnessedDifference/OccurrenceCoverage.lean)

For the obstruction, fix **any accepted** frame, scope labels and bit table. In the first interpretation the carrier is the index type itself, the index is the identity, and the report reads the table. In the second, embed each old occupant as `some x` and add `none`. Preserve every old report and assign `false` to the new occupant. All indexed values and all indexed equalities agree. Yet the new false fiber contains two occupants. The construction also works with either chosen bit, since acceptance supplies an occupant for each one. [Extension and classifier theorems](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean)

Every accepted table already distinguishes two old occupants. Adding a third prevents any pair from covering the extended carrier, whichever labels or report one tries. The two interpretations therefore disagree even on `Nonempty (Unnamed.UnorderedOccurrence X)`. The two classifier theorems quantify over **every predicate** whose input is the indexed Boolean function and indexed equality relation. The frame, scope labels, list and its length are fixed arbitrarily before that quantifier. A separately witnessed count of all occupants, a coverage certificate, or readings off the index enlarge this interface. [Pair coverage in the occurrence type](../../../lean4/research/unnamed_structure/C2/UnnamedStructure.lean)

**Open term.** Starting from the presented mark, which act by the parties supplies the intended `X`, its report, the index interpretation, and evidence that the index covers everyone in scope? The traced owners furnish the conditional implication and assign that act to the supplier. The extension proves why adding more tests among the same indexed occupants cannot provide it. [OWE-05 research program](README.md)

## Gluing two-ended charts

Write `p = (i,b)` for a local pole and `opposite p = (i,!b)`. For a certified chart, transporting its actual occupant through `poleAt`, flipping the bit and coming back through `endpointAt` computes DER-9150's own partner. This is definitional equality in `certified_partner_is_opposite`. All global claims below take the charts and generating links as supplied terms. [Local partner and endpoint coordinates](../../../lean4/WitnessedDifference/ReceiptPartnerIncidence.lean)

| Desired conclusion | Necessary and sufficient terms | Checked owner |
| --- | --- | --- |
| A common filling preserving every local distinction | No two opposite poles of the same chart become identified by the equivalence generated by the links. | `completion_iff_no_local_collapse`, [IncidenceIdentity](../../../lean4/IncidenceIdentity.lean) |
| A Boolean readout on the quotient distinguishing both ends of every chart | There is one orientation bit per chart such that `orientation i XOR b` agrees on every generating link. | `coloring_iff_chart_bits`, [new module](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean) |
| A unique map sending each quotient pole to its local opposite | For every generating link `p ~ q`, their opposites are identified in the generated equivalence. | `unique_partner_iff_compatible`, [new module](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean) |
| The descended partner is fixed-point-free | Given a partner with the displayed action on all poles, exactly the local noncollapse condition. The same action also makes the partner involutive. | `descended_partner_free_iff` and `descended_partner_involutive`, [new module](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean) |

The coloring proof reads each chart's orientation from its false pole. Local distinction fixes its true pole's color. Conversely, agreement on the generating links lets these local color reports descend by quotient factorization. For the partner, factor the quotient-valued map `p ↦ [opposite p]` instead. Its values on the quotient generators determine it everywhere. No claim that all quotient occupants belong to one partner orbit follows from these criteria. [Quotient factorization](../../../lean4/IncidenceIdentity.lean) · [Proofs](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean)

| Cycle with equal-vertex endpoint links | Locally distinct filling | Boolean readout on the quotient | Demands on the partner of vertex 0 |
| --- | --- | --- | --- |
| Triangle, vertices 0–1–2–0 | The three vertex labels | None. Each edge would force a color change, including the last edge returning to 0. | The charts at 0 require both 1 and 2. |
| Square, vertices 0–1–2–3–0 | The four vertex labels | Vertex parity distinguishes the ends of every edge. | The charts at 0 require both 1 and 3. |

`cycle_quotient_color_controls` checks both color results directly on the generated quotients. Each vertex has the representative `(i,false)`. The concrete readout transfers along this section by `vertex_coloring_iff_quotient`. `cycle_partner_conflicts` checks that both sets of generating links violate opposite compatibility. Thus the square isolates the extra agreement that even a successful coloring cannot supply. [Triangle owner](../../../lean4/WitnessedDifference/OccurrenceCoverage.lean) · [Square and quotient controls](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean)

## Replay and dependencies

```sh
lake build +WitnessedDifference.OccurrenceChartGluing:olean
```

Lean 4.33.0 checked 18 theorems. The module prints the dependencies for each declaration. [Proof module](../../../lean4/WitnessedDifference/OccurrenceChartGluing.lean)

| Kernel axiom dependencies | Declarations |
| --- | --- |
| None | `extension_breaks_unique_fibers`, `extension_preserves_indexed_observations`, `opposite_twice`, `certified_partner_is_opposite`, `descended_partner_involutive`, `competing_opposites` |
| `propext` | `extension_has_no_occurrence`, `square_coloring_and_competing_partners`, `cycle_partner_conflicts` |
| `Quot.sound` | `vertex_coloring_iff_quotient` |
| `propext`, `Quot.sound` | `bound_license_iff_coverage`, `no_indexed_observation_license`, `no_indexed_observation_occurrence`, `unique_partner_iff_compatible`, `descended_partner_free_iff`, `coloring_iff_chart_bits`, `cycle_controls`, `cycle_quotient_color_controls` |
