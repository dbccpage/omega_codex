# Reproduction

**AuthorityEffect** `None`

From the `swarm` folder, run the exact finite companion in standard Python.

```powershell
python -B code/replay.py
python -B -O code/replay.py
```

The result records a collision between `(0,0)` and `(1,-1)` under the sum report. The transfer control checks vector-zero to sum-zero on the two supplied rows and rejects the reverse transfer on `(1,-1)`. Eight assignments are examined per triangle rule set. The negative join is empty and the positive join consists of `000` and `111`. The card update yields `TTD → TD → D → D` with charges `3, 2, 1, 1`. The comparison covers all 63 target cards of length zero through five.

Run the proof companion from the pinned-toolchain directory.

```powershell
Push-Location lean4
try { lean Swarm.lean } finally { Pop-Location }
```

## Execution on 2026-11-20

Python 3.13.11 produced identical results in normal and optimized mode. Lean 4.33.0 elaborated the following four declarations.

| Declaration | Statement | Dependencies printed by Lean |
| --- | --- | --- |
| `quotient_factorization_iff` | A readout factors through the quotient by equal report iff it is constant on report fibers | `Quot.sound` |
| `collision_blocks_factorization` | A same-report pair with different readouts precludes a factor through the report | None |
| `triangle_empty` | Equality on the first two pairs contradicts inequality on the third | None |
| `triangle_positive` | The three equalities hold exactly on the two constant Boolean assignments | None |

The finite replays use original package fixtures and zero provider calls. The larger pilot, model-endpoint, Rust, and governed Lean results are source records. The paper's Woland specialization and adoption comparison are proposed. [Claim ledger](../swarm_claim_ledger.md)

## Reviewed revision validation receipts

Both checks were executed from the Anomalon repository root with HEAD at `989e1e9d6314017f56c186859ada6685b6b627f4` and a clean checkout. The interpreter was Python 3.13.11 from the Anomalon environment. The temporary directory is unique to each run.

```powershell
$testTemp = Join-Path ([IO.Path]::GetTempPath()) ('swarm-validation-' + [guid]::NewGuid().ToString('N'))
python -B -m pytest -o 'addopts=' -q -p no:cacheprovider --basetemp $testTemp omega_engine_woland/tests/test_teamwork_schedule.py omega_engine_woland/tests/test_teamwork_verdict.py
python -B -m omega_engine_operations.use_cases.cicd.republication_checklist_gate
```

| Command | Tool version or schema | Exit | Observed result |
| --- | --- | --- | --- |
| Focused teamwork schedule and verdict tests | pytest 9.1.1 | 0 | `40 passed in 209.04s` |
| Checklist-definition integrity | `omega.paper-republication-checklist.v1` | 0 | `PASS`, 9/9 channels and 52/52 check definitions, dual-home YAML parity PASS, runtime bindings PASS |

The checklist-definition integrity gate validates the checklist YAML, all 52 check definitions, dual-home byte parity, and runtime bindings. Its scope is the checklist itself. Manuscript evidence is recorded separately in the companion replays and the claim ledger. [Gate implementation](../../../omega_engine_operations/use_cases/cicd/republication_checklist_gate.py)

## Experiment boundary

The paper specifies a follow-up experiment whose command requires the companion test file from the implementation branch. It would use the triangle checker and Woland's host acceptance command, with fixture role and DDC observations on the retained teamwork v3 replay. The planned output is a scoped acceptance and recovery record with zero model launches. Native teamwork v4 execution, enforced model-view isolation, and matched-budget performance are separate experiments. [Manuscript](../swarm.md#52-woland-specialization)
