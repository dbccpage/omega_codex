# Isolated Lean variants

| Target | Verbatim source | Verified source | Verified scope |
| --- | --- | --- | --- |
| T01 | [t01_verbatim.lean](t01_verbatim.lean) | [t01_verified.lean](t01_verified.lean) | Occurrence placement, retained source links and card examples. |
| T03 | [t03_verbatim.lean](t03_verbatim.lean) | [t03_verified.lean](t03_verified.lean) | Finite flat-clock calibration, nonnegative forward ticks, and signed comparison. The verbatim source fails at line 59. |
| T06 | [t06_verbatim.lean](t06_verbatim.lean) | [t06_verified.lean](t06_verified.lean) | Rational Born cells, no-signalling, local exclusion, and repair floors. |

The [historical gate receipt](../derivations/t01_t03_t06_lean_gate_receipt.json) and the [relocation replay receipt](../derivations/t01_t03_t06_relocation_receipt.json) list the source hashes and each printed axiom dependency. Use the [PowerShell gate](../powershell/README.md#lean-replay) to replay these inputs against a pinned revision.

The [case M schedule](encounter_schedule.lean) checks the finite timing comparisons. The [payoff consumer](encounter_payoff.lean) imports the verified T06 module. Use the encounter option of the [Lean replay](../powershell/README.md#lean-replay) to build both.

The [Living Decision consumer](living_decision.lean) proves the finite branch payoffs, policy thresholds, setting-error budget and discarded-input bound. The [Living Decision replay](../powershell/verify_living_decision.ps1) checks its declarations together with the named T06 and payoff dependencies.
