# Receipt travel across an application boundary

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/06_review_woland_receipt.md`

The chain matches the fixture obstruction: 13 verified histories, 4 writers, 36 pairs, including `current` against `wrong_reference`. A finding label is not a write and is not a grant.

Task: deliver one attributable revision through an application boundary and settle the effect by an independent read of the target. Comparison class: label-only handoffs, exact-reference handoffs, and handoffs that also carry a live grant and both current endorsements. Cost measure: lost corrections, stale approvals, blocked permitted actions, and duplicate writes after uncertain completion, counted on that boundary. The serial fixture does not take that measurement.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Matches [TFQ-0684](../03_finite_obstruction/tfq_0684_evaluator_authorization_boundary_factorization_obstruction.md) (`EvalAuthFactor`: finding labels are neither grants nor writes) and remains open beyond M1's conditional `OWE-05` bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: Across 13 histories and 36 pairs (4 writers), a finding label or `wrong_reference` handoff agrees with `current` locally while failing application-boundary authorization and independent target verification.

obstructs: Unendorsed finding labels and unchecked serial handoffs cannot certify boundary-crossing writes without live grants and independent reads (`receipt_travel` stays OPEN).
