# OEWAS-009: bounded cross-engine ingress parity

AuthorityEffect: `None`.

The existing typed Woland instruction ingress remains the admission boundary.
The new native detector port screens the existing `AntiSkillSubjectV1` at
`PRE_DISPATCH` and `PRE_SEAL`. OEEIS receives blockers as inactive candidates only.
All current stores use the canonical `_ic` routing introduced by OEWAS-007.

## Explicit native deployment

```python
from pathlib import Path
from omega_engine_woland.infrastructure.estates.oewas_native_anti_skill import load_native_anti_skill_gate
from omega_engine_woland.runtime import build_woland_spine

# Supply the SHA-256 from the deployment you reviewed, rather than discovering trust.
gate = load_native_anti_skill_gate(binary_path, reviewed_binary_sha256).unwrap()
spine = build_woland_spine(repository_root, anti_skill_gate=gate)
```

The same adapter instance is attached to the swarm and its bout service. Choosing
both `anti_skill_gate` and the legacy `anti_skill_runtime` raises an error. Without
an explicit native deployment, the existing default gate holds and live dispatch
stops. The binary pin is checked on load and before every evaluation. Actual live
bouts still require their existing admitted instruction plan and mediated seat
transport; detector clearance does not replace either requirement.

The native `anti_skill_detect` action supports `describe` and `evaluate` under
`omega.native.anti-skill-request.v1`. Its compiled snapshot reuses these unchanged
canonical proposed specifications:

- `truth-bounded-as-unrestricted` (HOLD)
- `truth-model-self-certification` (REFUSE)
- `truth-proposal-authority-collapse` (REFUSE)

Snapshot identities bind exact specification bytes, native evaluator/protocol
source, supported stages and scopes. The deployed scopes are `candidate_patch`,
`candidate_result`, and `woland_bout_dispatch`; every claimed scope must be covered
before CLEAR. The historical PROPOSED status, `runtime_enforcement:false`, old
implementation digest and human-admission records remain unchanged. The new
compiled deployment is a distinct bounded detector snapshot, with
`can_authorize:false`.

## Correlation and readback

Python's existing closed subject decoder recomputes its semantic identity. The
native decoder independently checks strict raw UTF-8 JSON (32 KiB limit), exact
task/request tag cardinality, stage, raw SHA-256 and expected deployment pins.
Decisions bind those fields and hash their complete envelope. The named wire
profile is `omega.native.antiskill.json.v1`: sorted compact UTF-8 JSON; it makes no
RFC 8785 or JSON-LD canonicalization claim. Native validation alone does not
recompute Python's NFC-normalized semantic subject identity.

Woland rejects a foreign-task outcome before trace, antibody or genealogy writes.
Pre-seal decisions must bind the result subject and the same registry/profile
used before dispatch. Neither a missing host nor unavailable verification becomes
CLEAR. A native truth-boundary HOLD hit remains HOLD, with its hit identity.

New OEEIS candidate payloads retain their existing location under
`_ic/nara/_archive/telemetry/antibodies`. Each new record adds `source_run_id` and
`source_task_id`; old records read with empty defaults. Before returning IDs, the
adapter verifies candidate status, authority, correlation, evidence hash, catalog
readback and exact LF UTF-8 payload bytes. These candidates are excluded from
admitted guidance. Repeated defects update the latest correlation and `times_seen`;
this is not a per-observation event ledger or exactly-once delivery. A failed
readback returns a typed residual; partial inactive files may remain. The original
bout verdict is preserved.

## Reproducible acceptance scope

See `omega_engine_operads/receipts/oewas009_20261011/report.json`
for exact source pins, commands, real RED/GREEN runs, negative controls and scoped
mutation results. Tests cover the compiled native trio, explicit deployment,
wrong-task/stage/pin/subject decisions, replay, OEEIS readback and storage failures.
The composed positive control uses outer non-fixture orchestration around an
explicitly offline native fixture bout. It exercises native detectors and real IC
stores, makes zero provider calls, retains native `NOT_MEASURED`/`COMPOSTED` evidence and confers no admission
or mathematical certification. Full paid-provider operation, universal producer
routing, detector admission and general mathematical correctness remain separate
obligations. Historical `_ic` and NARA receipt bytes remain untouched.
