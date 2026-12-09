---
name: techne-sprint-vp-briefing
description: "Brief the VP of Engineering on sprint delivery and risk for the next engineering council meeting."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-vp-briefing`

**AuthorityEffect:** `None`. Engineering diagnosis only; Blackrod enforces, humans promote (`COMPLETED_SADC_VP` boundary).
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#human-promotion-and-risk-escalation).

## Pre-Gate (HARD BLOCK)

Verify `completion.md`, `devops_review.md`, and `retrospective.md` on the same candidate:

```bash
python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
  --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage retrospective
```

## Audit & Risk Protocol

1. **Evidence Audit:** Verify every `DONE_WITH_RECEIPT` story points to an actual non-empty `evidence/` artifact matching the story scope. Strip credit for missing/empty paths (`DONE_BUT_EVIDENCE_MISSING`).
2. **Test & Code Quality Audit:** Confirm `techne-code-soviet-inspector`, `sprint_gate_verifier`, and mutation witnesses passed without tautologies, silent skips, or mock-only illusions.
3. **Architecture & Boundary Audit:** Check Clean Architecture inward dependencies, `AuthorityEffect: None`, and `human-promotion-firewall` compliance. See [`architecture-drift.md`](references/architecture-drift.md).
4. **Root-Cause & Severity Scoring (`[0.00, 1.00]`):** Classify findings per [`root-cause-analysis.md`](references/root-cause-analysis.md).
   - `0.00 - 0.30`: Low — resolved within sprint team.
   - `0.31 - 0.70`: Medium/High — emit `1_issues/blackrod_action_report.md` for Blackrod enforcement.
   - `> 0.70`: Critical — **mandatory escalation** to `/techne-sprint-svp-briefing {NNN}` with `1_issues/vp_escalation_to_svp.yaml` and `1_issues/svp_briefing.md`.
5. **Emit `vp_briefing.md` & Verify Closure:** Set `Status: COMPLETED_SADC_VP` (never `COMPLETED`) and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage archive \
     --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/archive_gate_receipt.json
   ```

## References

- [`architecture-drift.md`](references/architecture-drift.md) — drift criteria and blunt report style
- [`council-relationship.md`](references/council-relationship.md) — SVP/council inputs and triggers
- [`root-cause-analysis.md`](references/root-cause-analysis.md) — severity tiers and Blackrod report schema
