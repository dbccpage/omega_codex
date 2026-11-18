# Paper 014: Evaluation and Authorization

- **Status:** Active implementation paper (draft 0.1, 2026-11-15)
- **Selection:** `N-OBS-10`
- **Owed statement:** `SRC-e2197507111a929d` in Paper 004, status `SOURCE_CLAIM_OWED_REVIEW`. This paper checks the separation. It does not edit Paper 004 and it does not insert a DAG node.
- **Companions:** [Paper 004](../050_institutional_knowledge_and_witnessed_difference/README.md) (cited, not modified), [Paper 011](../120_institutions_shared_warrant_and_suppression_of_correction/README.md), [Paper 013](../140_same_assertion_benchmark/README.md), [derivation record](../../../dag/derivations/observer_context_2026_11_15/README.md)

A reported evaluation needs a reporter and a content. A finding also needs a governing standard and admissible evidence. An authorization also needs an issuer, a mandate, and a scope. Salience and confidence are stored beside the packet. Neither function reads them.

The qualia packet says the exchange felt hostile, with salience 9 and confidence 9, and with no standard and no admissible evidence. It is a report. It is not a finding of misconduct and it is not an authorization.

## Checked statements

[EvaluationSeparation.lean](lean4/EvaluationSeparation.lean) has 12 theorems, Lean 4.35.0, no `sorry`, no `native_decide`, and no `Classical.choice`. The axiom receipt is [evaluation_separation_axioms.txt](receipts/evaluation_separation_axioms.txt). The Python companion is [evaluation_separation_check.py](code/evaluation_separation_check.py). Fixtures: [positive.json](fixtures/positive.json), [negative.json](fixtures/negative.json). The regenerated receipt is [evaluation_separation_receipt.json](receipts/evaluation_separation_receipt.json).

`reported_does_not_entail_finding` and `finding_does_not_entail_authorization` are the two strict gaps. `no_standard_no_finding`, `inadmissible_evidence_no_finding`, `no_mandate_no_authorization`, and `out_of_scope_no_authorization` name the missing gate. `salience_is_not_a_finding_parameter` and `confidence_is_not_an_authorization_parameter` say that equal packets yield equal gates whatever salience or confidence is stored beside them. `felt_hostile_is_not_a_misconduct_finding` is the qualia witness.

The negative fixture carries a `claimed_stage` decoy. The checker does not read it. A loud hostile report stays a report. A finding without a mandate stays a finding. A packet with no reporter is not a report.

## Claim hygiene

This is a finite certification ladder. It does not decide a real misconduct case, and it does not treat confidence or felt hostility as a mandate. The DAG node `SRC-e2197507111a929d` remains `SOURCE_CLAIM_OWED_REVIEW` until a counted ledger update promotes it. The check itself is recorded under [observer_context_2026_11_15](../../../dag/derivations/observer_context_2026_11_15/README.md).
