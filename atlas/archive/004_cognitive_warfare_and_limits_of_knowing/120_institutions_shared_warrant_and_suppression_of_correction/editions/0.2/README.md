# Paper 011, edition 0.2: Suppression of correction

- **Status:** Edition 0.2 (2026-11-15). Draft 0.1 in the [paper root](../../README.md) is unchanged, including the 9 theorems of [InstitutionalCorrection.lean](../../lean/InstitutionalCorrection.lean).
- **Selection:** `U-DEC-10`, the portfolio's institution finalist
- **Proposal path:** [v0.2/suppression_detection.md](../../v0.2/suppression_detection.md)
- **Derivation:** [observer_context_2026_11_15](../../../../../dag/derivations/observer_context_2026_11_15/README.md)

Five voices are the indices 0 through 4. A correction attempt is `suppression_of_correction` when the corrector is one of those voices, the blocking voice is one of those voices, the corrector had write access, the attempt was blocked, and the attempt was appended to the log. The same attempt with the log bit off is `dropped_suppression`. A later observer's exposed payload is then 0. The class does not read a deception flag, an encoding-fault flag, or a manipulation flag, and it does not read whether the incumbent content was false.

`exampleBlocked` has `contentFalse = false`. The block is still suppression. That is the Frankfurtian case in this edition: the institution can prevent recovery of a correction without the classifier needing the incumbent claim to be false. If the log drops the attempt, a later observer cannot recover the payload. That is the same recovery failure as draft 0.1's `suppression_prevents_reopen`, stated here for a named attempt rather than a bare witness integer.

An outsider index, a writer who is not blocked, and a voice without write access are `not_suppression`. The negative fixture calls each of those suppression. The checker refuses the decoy.

## Checked statements

[SuppressionEdition.lean](lean4/SuppressionEdition.lean) has 10 theorems, Lean 4.35.0, no `sorry`, no `native_decide`, and no `Classical.choice`. The axiom receipt is [suppression_axioms.txt](receipts/suppression_axioms.txt). The Python companion is [suppression_check.py](code/suppression_check.py). Fixtures: [positive.json](fixtures/positive.json), [negative.json](fixtures/negative.json). The regenerated receipt is [suppression_receipt.json](receipts/suppression_receipt.json).

This edition does not extend the draft 0.1 theorem census. Paper 011's replay still expects 9 theorems in `InstitutionalCorrection`.

## Claim hygiene

The model is a finite log rule for five named indices. It is not a finding about any historical institution. A logged suppression is recoverable from that log. A dropped attempt is not. The edition does not invent a side channel that would restore a dropped payload.
