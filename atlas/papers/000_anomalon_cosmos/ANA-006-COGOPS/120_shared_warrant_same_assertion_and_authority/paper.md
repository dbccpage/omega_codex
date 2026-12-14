# Shared Warrant, the Same Assertion, and Evaluation Authority

Papers 011, 013, and 014, with edition 0.2 of Paper 011. Omega Codex reading edition. The three source folders were `120_institutions_shared_warrant_and_suppression_of_correction`, `140_same_assertion_benchmark`, and `150_evaluation_authority_separation`. This folder replaces them. The drafts are dated 2026-11-15. [Proofs](paper.lean) · [Finite checks](paper.py)

## Abstract

Copying a report, attending to it, and being allowed to act on it are different operations. Five copies of one lineage still have one root. A room that agrees with itself can still be wrong until an outside probe is admitted. A blocked correction is recoverable later only when the attempt stays on the log. The same claim string can change in salience while the admitted worlds stay fixed, or the admitted worlds can change when a declared rule accepts a new observation. A report with a speaker and a content is not yet a finding, and a finding is not yet an authorization. Salience and confidence sit beside those gates. Neither gate reads them.

The statements below are finite. They are not a sociology of committees, a record of a human subject, or a mandate.

## Copying a witness

Let a report be a function from a history to a readout. Repeating that function any positive number of times yields the same list of readouts on two histories exactly when the single readout agrees. If a second question still separates those histories, no function of the repeated list can answer it. The theorems are `shared_ancestry_same_kernel` and `duplicated_witnesses_cannot_resolve_split_fiber`. Both depend on `propext`.

The executable count matches that shape. Five reports with root `anc_A` have effective lineage count 1. Three reports with roots `anc_0`, `anc_1`, and `anc_2` have effective lineage count 3.

Three witnesses can also emit the flipped bit of the world and still agree with each other. Every pair then disagrees zero times, and every witness differs from the world. An independent probe that returns the world bit differs from each of them. The theorems are `zero_internal_disagreement_with_all_wrong` and `external_probe_breaks_false_consensus`, both on `propext`. The checker runs the same pattern on two labels, `secular_committee` and `canonical_tradition`. At probe budget 0 the recorded decision is `false_consensus_undetected`. At budgets 1 and 2 it is `false_consensus_broken_by_probe`. The label does not change the row.

Two locally faithful stages can still collide on a coarser question. On states `0, 1, 2, 3`, stage A keeps parity and stage B copies that bit. States 0 and 2 then share the composed readout while the global bit, true only for states at least 2, differs. Keeping the high bit beside the composed readout separates them again. The theorems are `local_stages_sound_yet_composed_fails_global` and `joint_refinement_recovers_global`. The first depends on `propext`. The second depends on `propext`.

## A blocked correction

A review rule can demand more evidence from a challenger than from the incumbent. When the evidence meets the incumbent threshold and misses the challenger threshold, the incumbent passes and the challenge fails. That is `asymmetric_burden_blocks_matched_challenge`, on `propext`.

Recording the challenge is a separate bit. If the archive does not already contain the witness and the rule discards it, a later lookup still fails. If the rule keeps it, the lookup succeeds. Those are `suppression_prevents_reopen` (`propext`) and `retained_dissent_enables_reopen` (`propext` and `Quot.sound`).

On evidence levels 1 through 6, a symmetric threshold of 2 admits challenges 2 through 6 and blocks none. Raising the challenger threshold to 5 blocks 2, 3, and 4. With the log off, the reopen list is empty. With the log on, the reopen list is 2 through 6. The same rows appear under the labels `secular_board` and `ritual_or_religious_hierarchy`.

Edition 0.2 names the attempt. Five voices are the indices 0 through 4. An attempt is `suppression_of_correction` when the corrector and the blocking voice are both listed, the corrector had write access, the attempt was blocked, and the attempt was logged. The same attempt with the log bit off is `dropped_suppression`, and a later observer's exposed payload is 0. A logged block of payload 2 exposes 3, because a stored correction is stored as the payload plus one. The class does not read whether the incumbent content was false. The example block has `contentFalse = false` and is still suppression. An outsider index, a writer who is not blocked, and a voice without write access are `not_suppression`.

The ten edition theorems have empty recorded axiom sets: `five_voices_are_listed`, `logged_block_is_recoverable`, `dropped_block_is_not_recoverable`, `later_observer_payload_is_none_when_dropped`, `missing_write_access_is_not_suppression`, `unblocked_writer_is_not_suppression`, `outsider_is_not_suppression`, `suppression_is_distinct_from_other_failure_names`, `payload_does_not_change_suppression_class`, and `frankfurt_block_needs_no_false_content`.

The nine draft theorems and these ten edition theorems are separate censuses. The edition does not replace the draft.

The original companion also compared a 121-state reserve fixture, with counts `{"false": 20, "true": 101}`, verdict `underdetermined`, and authorization `denied`. That comparison imports `witnessed_decisions` and is not replayed by `paper.py`.

## The same claim string

Worlds are the four pairs of a consent bit and a welcome bit. The claim token is fixed. An observation is admitted only by the declared rule. A felt state is never evidence. A welcome or testimony observation is evidence only when the rule lists it and the consent bit is true.

Case A is the same claim, the same admitted mask, and a changed salience coordinate. Case B is the same claim, unchanged salience, and a changed mask. The checker recomputes the mask from the observations. It does not read a case label.

Hope, prayer, dreaming, reasoning, and inference are case A on the positive fixture. Dreaming names world 0, and that world is not in the admitted mask. Learning with a consensual welcome observation, and religion with testimony while the rule is on, are case B. They drop the consenting unwelcome world and keep the consenting welcome world. A non-consensual welcome observation, and testimony while the rule is off, leave the mask unchanged.

The case and mechanism theorems are the twenty-two declarations in the `SameAssertion` namespace. `hope_changes_salience_not_worlds`, `prayer_changes_salience_not_worlds`, `dreaming_does_not_admit_its_world`, `reasoning_reweights_salience_on_fixed_mask`, and `inference_does_not_shrink_mask` depend on `propext`. The other seventeen have empty recorded axiom sets.

Case A has a global section: consent true, welcome still free, salience changed. A cover that forces the shared welcome bit both ways has no global section. Over the two-bit search, the kiss cover has two solutions and the conflicting cover has none. A two-point overlap value is always a coboundary. A separate triangle whose three overlap bits are all 1 is not a coboundary. That triangle is a control. It is not a claim that the encounter is Bell-nonlocal. A HoTT or higher-category lift of the cover is not a theorem here.

The negative fixture asks hope and prayer to count as case A after they have added a welcome observation, and asks a changed claim string to count as the same assertion. Each of those rows fails the mechanism check.

## Report, finding, authorization

A reported evaluation needs a reporter and a content. A finding also needs a governing standard and admissible evidence. An authorization also needs an issuer, a mandate, and a scope.

The packet that says an exchange felt hostile, with salience 9 and confidence 9 and with no standard and no admissible evidence, is a report. It is not a finding and it is not an authorization. A checked finding without a mandate stays a finding. A full mandate in scope authorizes. Evidence that fails admissibility stays a report. A finding whose scope bit is off stays a finding.

`no_standard_no_finding`, `inadmissible_evidence_no_finding`, and `no_mandate_no_authorization` depend on `propext`. The other nine `EvaluationSeparation` theorems have empty recorded axiom sets. `salience_is_not_a_finding_parameter` and `confidence_is_not_an_authorization_parameter` say that equal packets yield equal gates whatever salience or confidence is stored beside them.

The negative fixture carries a `claimed_stage` decoy. The checker does not read it. A loud hostile report claimed as authorized stays a report. A finding claimed as authorized stays a finding. A packet with no reporter is not a report.

These gates check the separation named by owed statement `SRC-e2197507111a929d`. They do not edit that statement, and they do not promote its ledger status.

## What was checked, and what was not

`paper.lean` holds 9 + 10 + 22 + 12 theorems in the four namespaces above. The axiom notes are the recorded `#print axioms` transcripts from the source drafts under Lean 4.35.0. This reading edition did not re-elaborate the file, so those dependencies are cited from the transcripts rather than from a new run.

`paper.py` replays the inlined positive and negative fixtures for the same-assertion, suppression, and evaluation checks, and it replays the lineage, probe-budget, composition, and dissent-retention counts. It does not replay the 121-state reserve comparison.

This paper does not decide a misconduct case, record a human subject, or treat felt hostility, hope, prayer, or a dream as evidence. Religion changes the admitted mask only under a rule that the fixture stipulates. The institutional rows are finite rules on named indices and small evidence levels. They are not a finding about any historical institution.
