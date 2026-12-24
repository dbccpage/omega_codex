# Long-horizon v4 pilot — PR #1590 review repair notes

AuthorityEffect: None. GenesisEffect: None. This file reconciles the
PR #1590 review findings against the staged pilot package. It authorizes
nothing: no merge, no DB write, no CI change, no gate promotion.

Scope of this ancillary packet: CI disposition, the `BYPASSRLS`
recommendation (`m0/DB_ROLE_RECOMMENDATION.md`), and this reconciliation.
The demo and SQL repairs themselves land in sibling staged files in this
repair tree; they are referenced here, not reproduced or re-verified here.

## Finding-by-finding disposition

| # | Finding | Disposition | Where / fence |
|---|---|---|---|
| 1 | P0 — demo | Repair staged in sibling files (demo). Not re-verified in this packet; its own receipt/checks in the sibling staging are the evidence, and only for what they actually ran. | Sibling staged demo files. A repaired demo is a finite/synthetic control unless it runs on real fetched data; it does not by itself promote any gate. |
| 2 | P0 — SQL trigger | Repair staged in sibling files (SQL). The candidate DDL remains candidate/additive and unexecuted against any live database in this packet. | Sibling staged SQL files; original trigger was the deferred constraint trigger `alternative_nonempty` / `require_nonempty_alternative()` in `m1/sql/001_candidate_additive.sql`. Syntax/trigger behavior stays unverified until run on a disposable database and receipted there. |
| 3 | P1 — fidelity | Addressed only to the extent the sibling demo/SQL repairs change the fidelity handling (exact vs stronger/specialization/finite-instance labels on `alternative_target.fidelity`, exact-binding query in `m1/sql/002_queries.sql`). No new fidelity evidence is claimed here. | Gate Q08 remains PARTIAL: no Lean re-run, named declarations not all fetched. A stored fidelity label is not a checked entailment. |
| 4 | P1 — retraction | Addressed only to the extent the sibling repairs change retraction-route handling (`routes_surviving_retraction` in `m1/sql/002_queries.sql`; Q10 synthetic control in the demo). No real retraction-route data was fetched. | Gate Q10 remains PARTIAL (synthetic control only; real retraction route data absent). |
| 5 | P1 — cache | Addressed only to the extent the sibling demo repair changes checkpoint/cache resume behavior (`stage_*.json` cache + checkpoint `done` set in `m2a_m3/demo.py`). | Gate Q15 remains PASS on its existing evidence (checkpoint resume + canonical hash equality; duplicate/stale controls). The cache repair does not extend Q15's denominator beyond the interrupt/resume run it was checked on. |
| 6 | P1 — containment | No containment claim is promoted by this packet. Whatever boundary the sibling repairs tighten, containment beyond the fetched/staged set (full-tree census, live DB, mirror/deleted-source checks) remains unestablished. | Gates Q01/Q09/Q13/Q16 remain PARTIAL on their stated missing witnesses. Staged-only repair; nothing here widens the package's authority or reach. |
| 7 | CI — `pr-fast` failure | **Pre-existing, stale workflow paths; separate change; not repaired in this PR and CI is not weakened.** See §CI below. | Repair belongs in its own PR against the workflow/gate paths, verified on a base where the failure reproduces. |
| 8 | CI — Vercel failure | **Separate and uninvestigated here.** No cause is asserted. | Do not attribute it to this PR or to `pr-fast` without its own log evidence. |
| 9 | DB role — `BYPASSRLS` on `arlo_ro` | Recommendation written; no DB change made by Arlo. Jeremy granted `BYPASSRLS` to `arlo_ro` on 2026-12-24 so `omega_memory` RLS tables could be read; the recommendation replaces that with a narrow, SELECT-only, time-boxed audit role and ends with revoking `BYPASSRLS`. | `m0/DB_ROLE_RECOMMENDATION.md` — exact SQL for Jeremy to execute, including verify queries and the revoke step. |

## CI: `pr-fast` (separate change, do not weaken)

Observed failure: `ModuleNotFoundError: No module named 'anomalon'`
from the workflow command

```text
python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate
```

This is stale-path breakage, in two layers, both predating this PR
(the same stale `pr-fast` failure is recorded against earlier PRs in
`~/memory/topics/aleph-ir.md` and `~/memory/topics/aleph-campaigns.md`):

1. There is no `anomalon/` package at the repo root, so the module path
   `anomalon.omega_engine...` cannot resolve. The gate actually lives at
   `omega_engine_operations/use_cases/cicd/pr_fast_gate.py`.
2. A second stale layer references `omega_engine/crates_rs`, where the
   current tree has `src/omega_engine/` instead.

Disposition and fences:

- **Not in this PR.** The pilot package is documentation/staging under
  `atlas/documentation/long_horizon_v4_pilot/`; rewiring CI paths is a
  separate change with its own review.
- **Do not weaken CI to get green**: no deleting the `pr-fast` job, no
  `continue-on-error`, no narrowing what the gate checks. The repair is
  to point the workflow at the gate that exists (correct module path /
  `PYTHONPATH` for `omega_engine_operations/.../pr_fast_gate.py`, and
  `src/omega_engine/` in place of `omega_engine/crates_rs`), then show
  the gate actually running its checks — a green job that runs nothing
  is not a repair.
- The separate CI PR should demonstrate the failure reproducing on its
  base (or cite this record) and the gate executing after the path fix,
  so the fix is distinguishable from a gate that silently no-ops.
- Until that lands, `pr-fast` red on this PR is inherited breakage, not
  evidence about the pilot package — and, symmetrically, this PR claims
  no CI verification it did not get.
- The Vercel failure is a separate signal, uninvestigated in this
  packet; no cause is asserted for it here.

## Gates: unchanged

Repair evidence in this packet does not promote any gate.

- **Q15 PASS** — unchanged, on its existing denominator (interrupt/resume
  run: checkpoint resume + canonical hash equality, duplicate/stale
  controls).
- **Q01–Q14 and Q16 PARTIAL** — unchanged, each on the missing witness
  stated in `m2a_m3/gates.json` (full-tree alias table, human disposition
  review, accepted registration, typed term revisions, real split/merge
  and retraction-route data, grouped-premise attestation, real
  binder-scope data, Lean re-run, mirror/deleted-source live check, real
  equivalence proposals, domain-change re-comparison, full
  declaration/license inventory, v1/v2 release pair, full selected-tree
  link resolution).
- **526 units remain unreviewed** (Q02 denominator; segmentation/counts
  are real, human disposition review is absent and is not invented).
  Nothing in the demo/SQL/CI/`BYPASSRLS` repairs reviews them.

A bounded repair never closes a gate; only evidence carrying the full
gate denominator earns promotion, and none of the repairs here carries
one. If a sibling repair's own checks change a gate's evidence class,
that change must be receipted in the sibling staging and reconciled
against `gates.json` explicitly — it is not assumed here.

## What this packet does not establish

- That the sibling demo/SQL repairs are correct (referenced, not
  re-verified here).
- That any candidate SQL has executed anywhere, or that the live schema
  matches the candidate schema (M0 live inspection was BLOCKED in the
  original run; `omega_memory` table counts in the staged docs are
  supplied, not recomputed).
- Any cause for the Vercel failure.
- Any change to the 526 unreviewed units, the Q15 PASS, or the PARTIAL
  gates.
- Any DB state: the `BYPASSRLS` recommendation is a document for Jeremy
  to execute; Arlo made no DB writes.
