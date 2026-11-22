# PowerShell verification

## Lean replay

From the repository root, with PowerShell 7 and the pinned Lean toolchain installed:

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/scripts/run_lean_gate_t01_t03_t06.ps1
```

The gate defaults to commit `3133ab2abc94473f341c7bdaed04e60379fb6135`. It checks the variants in [lean4](../lean4/README.md) against that commit's exported Lean sources. Use `-PinnedCommit` to replay another revision and `-ReceiptPath` with a new filename to save a receipt. The receipt records the resolved commit and the toolchain used in the export. The verbatim T03 failure at line 59 is an expected control.

The encounter gate checks T01/T03/T06, the expected verbatim T03 failure and the two case M modules. It compiles T06 as the payoff proof’s import. The [current encounter receipt](../docs/evidence/encounter_module_replay.json) records the source paths, invocation and dependencies. The [previous encounter receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/encounter_lean_receipt.json) retains its original paths.

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/scripts/run_lean_gate_t01_t03_t06.ps1 -PinnedCommit daa9cec2eb58801d859bf38ee8b737960dd1c066 -IncludeEncounter
```

Run the [Living Decision gate](verify_living_decision.ps1) from the repository root with the core revision recorded in the [audit receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_audit_receipt.json).

```powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/scripts/verify_living_decision.ps1 -PinnedCommit 23a2fad6e94a3a1e8ea118c6e875c637311d118b
```

The [baseline Living Decision and lamp replay](../docs/evidence/lamp_module_replay.json) checks 36 Lean declarations, both compiled T06 tables and 25 named Rust tests (5 encounter, 13 Living Decision, 7 lamp). The [prior lamp receipt](../docs/evidence/lamp_replay.json) identifies the pre-migration sources. For either gate, a fresh `-ReceiptPath` can point into `experiments/gerunds_reunion_astra/docs/evidence/`. The current receipts record the source digests and the output paths used in their runs. Without `-PinnedCommit` the Living Decision gate defaults to `daa9cec2eb58801d859bf38ee8b737960dd1c066`, the core revision in the [earlier review receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_review_receipt.json).

## Standalone finite checks

Copy these three scripts into one fresh scratch directory and run them there in the order shown.

```powershell
pwsh -NoProfile -File ./verify_finite_checks.ps1
pwsh -NoProfile -File ./verify_g04_g07_and_neon.ps1
pwsh -NoProfile -File ./verify_independent_claims.ps1
```

The first two scripts write timestamped receipts beside their copies. The independent checker records the SHA-256 of both receipts and their generator scripts. The review record identifies which claims each check supports and the defects found in review. [Verification record](../docs/review_findings.md#verification-record-and-checker-defects)

## Retired scripts

The five Astra launchers produced the 21 completed runs. The N2–N4 exporter assembled the evidence bundle, and the original T01/T03/T06 gate used the earlier source layout. The programs are available together at commit `c9665e6c62639af8194830772e49c2aa2526c7df`. [Historical PowerShell sources](https://github.com/dbccpage/omega_codex/tree/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/powershell) · [Run records and evidence bundle](../docs/derivations.md#archived-evidence)

## Decision review controls

From the experiment directory, run the following with Python 3.11 or later and a Rust compiler on PATH.

```text
python scripts/replay_decision_review.py
```

This runs the [five standard-library Python tests](../code/python/test_replay.py), then compiles and runs the Living Decision and lamp Rust suites in a temporary directory, one at a time. It checks the repository binary-box input against the digest in the baseline receipt. To record another run, add `--receipt` and a new output filename. The [focused receipt](../docs/evidence/decision_review_replay.json) records the actual tests, commands, tool versions, and input hashes. The earlier gates still supply the Lean evidence. Inside a checkout of Omega Codex, `python tools/check_paper.py --verify-history` also verifies the archived inputs against local Git objects.
