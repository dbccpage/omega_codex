# PowerShell checks and historical scripts

## Lean replay

From the repository root, with PowerShell 7 and the pinned Lean toolchain installed:

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/run_lean_gate_t01_t03_t06.ps1
```

The gate defaults to commit `3133ab2abc94473f341c7bdaed04e60379fb6135`. It checks the variants in [lean4](../lean4/README.md) against that commit's exported Lean sources. Use `-PinnedCommit` to replay another revision and `-ReceiptPath` with a new filename to save a receipt. The receipt records the resolved commit and the toolchain used in the export. The verbatim T03 failure at line 59 is an expected control.

For the encounter, add `-IncludeEncounter -PinnedCommit daa9cec2eb58801d859bf38ee8b737960dd1c066`. The gate builds T06 into the temporary project so the payoff proof imports the same checked source. The [encounter receipt](../derivations/encounter_lean_receipt.json) records the individual declarations and their dependencies.

Run the [Living Decision gate](verify_living_decision.ps1) from the repository root with the core revision recorded in the [audit receipt](../derivations/living_decision_audit_receipt.json).

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/verify_living_decision.ps1 -PinnedCommit 23a2fad6e94a3a1e8ea118c6e875c637311d118b
```

The current gate checks 36 existing Lean declarations, both compiled T06 tables, and 25 Rust tests. The [lamp replay](../living_decisions/lamp_replay.json) adds seven lamp and reserve controls to the 18 tests in the historical audit. Supply `-ReceiptPath` with a new filename to save the run. Without `-PinnedCommit`, the gate uses `daa9cec2eb58801d859bf38ee8b737960dd1c066`, the core revision in the [earlier review receipt](../derivations/living_decision_review_receipt.json).

## Standalone finite checks

Copy `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` to a scratch directory before executing them. They write receipt JSON beside the script. The [verification record](../paper.md#10-verification-record-checker-defects-and-repository-pins) lists their known checker limitations.

## Historical scripts

The original Lean gate is preserved as [historical_run_lean_gate_t01_t03_t06.ps1](historical_run_lean_gate_t01_t03_t06.ps1). The dispatch and bundle export scripts preserve their original path and output assumptions. They document how the source packets were created. The [source inventory](../docs/source_inventory.json) resolves their archived input and output names.
