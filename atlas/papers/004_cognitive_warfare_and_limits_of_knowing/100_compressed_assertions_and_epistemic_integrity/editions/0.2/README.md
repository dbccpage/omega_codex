# Paper 009, edition 0.2: Process-witness separation

- **Status:** Edition 0.2 (2026-11-15). Draft 0.1 in the [paper root](../../README.md) is unchanged, including the 22 theorems of [WarrantAndDeception.lean](../../lean/WarrantAndDeception.lean).
- **Selection:** `U-DEC-01`
- **Proposal path:** [v0.2/process_witness_separation.md](../../v0.2/process_witness_separation.md)
- **Derivation:** [observer_context_2026_11_15](../../../../../dag/derivations/observer_context_2026_11_15/README.md)

A failed assertion is classified from three records: whether the replay hash equals the source hash, an intent mark, and an independent process trace.

- Hash mismatch: `unclassified`, even if a strategic trace is present.
- Matching hash, divergence, self-reported strategic intent, and a trace that the strategic flip was observed: `strategic_deception`.
- Matching hash, divergence, intent mark `none`, and a trace that the encoder diverged: `encoding_fault`.
- Self-reported strategic intent with no trace: `unclassified`.
- Divergence with no trace: `unclassified`.
- Intent mark `none` on a strategic trace: `unclassified`.

`public_hashes_do_not_determine_class` uses the lie record and the bug record. Their hashes and divergence bit agree, and their classes differ. The class is therefore not a function of the public trace. The intent mark is not an authentication of the speaker. `authority_effect_is_none` and `classification_does_not_grant_authority` keep the authority effect at none. A fixture that sets authority to `mandate` is rejected by the checker even when the class would otherwise be strategic deception.

## Checked statements

[ProcessWitnessEdition.lean](lean4/ProcessWitnessEdition.lean) has 9 theorems, Lean 4.35.0, no `sorry`, no `native_decide`, and no `Classical.choice`. The axiom receipt is [process_witness_axioms.txt](receipts/process_witness_axioms.txt). The Python companion is [process_witness_check.py](code/process_witness_check.py). Fixtures: [positive.json](fixtures/positive.json), [negative.json](fixtures/negative.json). The regenerated receipt is [process_witness_receipt.json](receipts/process_witness_receipt.json).

This edition does not extend the draft 0.1 theorem census. Paper 009's replay still expects 22 theorems in `WarrantAndDeception`.

## Claim hygiene

The strategic class means the recorded mark and the recorded trace agree. It does not mean the speaker's intent has been authenticated. A self-report can itself be deceptive, which is why a self-report without a trace stays unclassified.
