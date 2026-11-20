# PowerShell checks and historical scripts

## Lean replay

From the repository root, with PowerShell 7 and the pinned Lean toolchain installed:

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/run_lean_gate_t01_t03_t06.ps1
```

The gate defaults to commit `3133ab2abc94473f341c7bdaed04e60379fb6135`. It checks the variants in [lean4](../lean4/README.md) against that commit's exported Lean sources. Use `-PinnedCommit` to replay another revision and `-ReceiptPath` with a new filename to save a receipt. The receipt records the resolved commit and the toolchain used in the export. The verbatim T03 failure at line 59 is an expected control.

The encounter gate checks T01/T03/T06, the expected verbatim T03 failure and the two case M modules. It compiles T06 as the payoff proof’s import. The [current encounter receipt](../next_ten_targets/encounter_module_replay.json) records the source paths, invocation and dependencies. The [previous encounter receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/encounter_lean_receipt.json) retains its original paths.

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/run_lean_gate_t01_t03_t06.ps1 -PinnedCommit daa9cec2eb58801d859bf38ee8b737960dd1c066 -IncludeEncounter
```

Run the [Living Decision gate](verify_living_decision.ps1) from the repository root with the core revision recorded in the [audit receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_audit_receipt.json).

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/verify_living_decision.ps1 -PinnedCommit 23a2fad6e94a3a1e8ea118c6e875c637311d118b
```

The [current Living Decision and lamp replay](../living_decisions/lamp_module_replay.json) checks 36 Lean declarations, both compiled T06 tables and 25 named Rust tests (5 encounter, 13 Living Decision, 7 lamp). The [prior lamp receipt](../living_decisions/lamp_replay.json) identifies the pre-migration sources. For either gate, add `-ReceiptPath` with a new filename to retain another run. Both receipts give the invocation from the repository root and the exact source digests. Without `-PinnedCommit` the Living Decision gate defaults to `daa9cec2eb58801d859bf38ee8b737960dd1c066`, the core revision in the [earlier review receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_review_receipt.json).

## Standalone finite checks

Copy `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` to a scratch directory before executing them. They write receipt JSON beside the script. The [verification record](../paper.md#10-verification-record-checker-defects-and-repository-pins) lists their known checker limitations.

## Historical scripts

The original Lean gate is preserved as [historical_run_lean_gate_t01_t03_t06.ps1](historical_run_lean_gate_t01_t03_t06.ps1). The dispatch and bundle export scripts preserve their original path and output assumptions. They document how the source packets were created. The [source inventory](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/source_inventory.json) resolves their archived input and output names.
