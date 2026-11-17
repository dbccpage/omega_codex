# Paper 013: Same-Assertion Benchmark

- **Status:** Active implementation paper (draft 0.1, 2026-11-15)
- **Selection:** `N-OBS-02`, the portfolio's same-assertion finalist
- **Companions:** [Paper 009](../009_compressed_assertions_and_epistemic_integrity/README.md), [Paper 010](../010_situated_inquiry_coupling_feedback_and_retained_distinctions/README.md), [Paper 011](../011_institutions_shared_warrant_and_suppression_of_correction/README.md), [Paper 014](../014_evaluation_authority_separation/README.md), [derivation record](../../../dag/derivations/observer_context_2026_11_15/README.md)
- **Outside pin:** [Abramsky and Brandenburger metadata](../../../runs/observer_context_2026-11-15/outside_sources/abramsky_brandenburger_1102.0264.json) for arXiv:1102.0264v7. The PDF is not copied into this archive.

The same claim token, "the encounter was welcome", is presented before and after a synthetic consensual encounter. Worlds are the four pairs of a consent bit and a welcome bit. An observation is admitted only by the declared rule: a felt state is never evidence; a welcome or testimony observation is evidence only when the rule lists it and the consent bit is true.

Case A is recovered when the claim string is unchanged, the admitted world mask is unchanged, and a salience coordinate changes. Case B is recovered when the claim string is unchanged, salience is unchanged, and the mask changes. The checker does not read a case label. The admitted mask is recomputed from the observations.

| Mechanism | Observable consequence | Limit |
| --- | --- | --- |
| Reasoning | Salience becomes the size of the admitted mask | The mask stays fixed |
| Inference | Attention to the welcome question can change | Both welcome values stay in the mask |
| Hope | Salience changes | Hope adds no observation |
| Dreaming | Salience changes while a dream world is named | That world is not admitted |
| Prayer | Salience changes | Prayer does not settle welcome and is not an efficacy claim |
| Learning | A consensual welcome observation narrows the mask | A non-consensual welcome observation is not admitted |
| Religion | Testimony narrows the mask when the declared rule lists it | With the rule off, the same testimony adds no worlds |

This is compatible with Paper 010's separation of task-coupling cadence from task value. Salience here is attention. It is not evidence and it is not a mandate. Flow is not one of the seven mechanisms.

## Checked statements

[SameAssertion.lean](lean4/SameAssertion.lean) has 22 theorems, Lean 4.35.0, no `sorry`, no `native_decide`, and no `Classical.choice`. The axiom receipt is [same_assertion_axioms.txt](receipts/same_assertion_axioms.txt). The Python companion is [same_assertion_check.py](code/same_assertion_check.py). Fixtures: [positive.json](fixtures/positive.json), [negative.json](fixtures/negative.json). The regenerated receipt is [same_assertion_receipt.json](receipts/same_assertion_receipt.json).

Case A and case B are `case_a_same_claim_same_worlds`, `case_a_salience_changes`, `case_b_same_claim_worlds_differ`, and `case_b_drops_only_unwelcome_consenting_world`. The seven mechanisms are the `changesSalience` and `changesAdmittedMask` theorems together with `learning_rejects_nonconsensual_welcome` and `religion_without_rule_adds_no_worlds`.

## Measurement cover

Case A has a global section on the declared cover: consent true, welcome still free, salience changed (`case_a_has_global_section`). A two-context cover that forces the shared welcome bit both ways has no global section (`specified_cover_overlap_has_no_global_section`). Over GF(2), the kiss cover has two solutions and the conflicting cover has none.

A two-point overlap value is always a coboundary, so that cover's first cohomology vanishes. The obstruction used for the conflict is the failed global-section test. A separate triangle control is not a coboundary when all three overlap bits are 1 (`triangle_conflict_is_not_a_coboundary`). That triangle is not a claim that the kiss is Bell-nonlocal. A HoTT or higher-category lift of this cover is outstanding. It is not a theorem of this paper.

## Claim hygiene

The fixtures are finite and synthetic. They do not record a human subject, a religious efficacy, or a dream as evidence. Hope, prayer, and dreaming change salience only. Religion changes the admitted mask only under a declared rule, and the rule is stipulated rather than validated.
