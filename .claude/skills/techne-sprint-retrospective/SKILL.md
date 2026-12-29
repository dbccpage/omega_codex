---
name: techne-sprint-retrospective
description: "Executes sprint retrospective analysis, root cause audits of blockers, and continuous process improvements."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-retrospective`

**AuthorityEffect:** `None`.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#cleanup-sprint-stopping-rule).

## Pre-Retrospective Hard Block

Confirm execution and DevOps review passed on the same candidate before opening the retrospective:

```bash
python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
  --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage devops
```

## Protocol

1. **Delivery & Quality Metrics:** Compare planned vs delivered points, check `evidence/` receipts, and record `techne-code-soviet-inspector` metrics (VETOs, anti-slop hits fixed, mutations killed).
2. **Root-Cause Findings:** Capture what caught real defects, what broke, and concrete action items with owners.
3. **Cleanup Stopping Rule:**
   - **0 actionable code/content defects remaining:** Record explicit termination in `## Cleanup Disposition` and create **no** `{NNN}-0` sprint.
   - **Actionable defects remain:** Create `omega_engine_ppo/plans/sprints/{NNN}-0/sprint_{NNN}-0_plan.md` citing the exact defect rows; `{NNN}-0` must run the full 6-stage workflow.
4. **Learning & Parity Latch:** If lessons surfaced, run scoped `auto-learn` / `auto-anti-skill` and `check_host_parity.py`; record the commit SHA or `none` under `## Meta-Learning`.
5. **Explicit Git Commit & Verification:** Stage named sprint paths only (never `git add -A`) and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage retrospective
   ```
6. **Handoff:** Proceed to `/techne-sprint-vp-briefing {NNN}`. Detailed steps: [`instructions.md`](references/instructions.md).

## References

- [`instructions.md`](references/instructions.md) — retrospective checklist and cleanup stopping rule
- [`example-session.md`](references/example-session.md) — compact retrospective transcript
