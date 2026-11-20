# Lean modules for the reunion experiment

## Maintained experiment modules

| Module | What it checks |
| --- | --- |
| [EncounterSchedule.lean](EncounterSchedule.lean) | Five timing comparisons for case M, including the opposing commitment windows and the camera gate. The optical bounds come from the analytic schedule. |
| [EncounterPayoff.lean](EncounterPayoff.lean) | Ten declarations connect the win count to the Bell score and compute the resource, local repair, marginals, reversal and controls. Imports `T06Verified`. |
| [LivingDecision.lean](LivingDecision.lean) | Twelve declarations for the two branches, cue-dependent choices, discarded information and timing certificates. Imports `EncounterPayoff`. The lamp’s separate two-row proof and seven Rust controls are in the [lamp experiment](../living_decisions/README.md). |

The module search root is this directory. The former stems `encounter_schedule`, `encounter_payoff` and `living_decision` correspond to the three rows above. The namespaces remain `Reunion.EncounterSchedule`, `EncounterPayoff` and `LivingDecision`. Use PascalCase for new module filenames, types, structures and predicates, lowerCamelCase for functions and data definitions, and snake_case for theorems and lemmas. Existing declaration names also identify checks in earlier receipts.

## Verified T01, T03 and T06 inputs

| Former filename | Maintained module | Scope |
| --- | --- | --- |
| `t01_verified.lean` | [T01Verified.lean](T01Verified.lean) | Adds dependency reports to the same occurrence, source-link and reading results. Nine declarations in `T01`. |
| `t03_verified.lean` | [T03Verified.lean](T03Verified.lean) | Repairs the historical proof and prints dependencies for six `T03` declarations. The positive denominator records supplied units. The results use raw forward ticks and signed comparisons. |
| `t06_verified.lean` | [T06Verified.lean](T06Verified.lean) | Fourteen `T06Review` declarations, including `cross_lowerL` and `cross_exclusion`. The integer repair inequality includes zero denominator. The uniform-input total-variation bound uses a positive denominator. |

## Verbatim controls

[t01_verbatim.lean](t01_verbatim.lean), [t03_verbatim.lean](t03_verbatim.lean) and [t06_verbatim.lean](t06_verbatim.lean) retain their original bytes and filenames. The historical T03 proof fails at line 59, column 6. T01 and T06 elaborate. Each verbatim file shares declarations with its verified partner, so the gate checks each file in isolation. [Original receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_lean_gate_receipt.json) · [Relocation receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_relocation_receipt.json)

## Replay and receipts

The [PowerShell instructions](../powershell/README.md#lean-replay) give both targeted commands. The [encounter replay](../next_ten_targets/encounter_module_replay.json) covers the three verified inputs, the verbatim controls, the schedule and the payoff. The [Living Decision replay](../living_decisions/lamp_module_replay.json) covers T06, the payoff and Living Decision, both compiled T06 tables, and the three Rust suites. These scopes overlap on T06 and the payoff. Across the six maintained and verified files, 56 distinct declarations print their axiom dependencies.

