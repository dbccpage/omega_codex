---
name: techne-sprint-svp-briefing
description: "Escalate unmanageable sprint issues, firewall breaches and high risks (above 0.7) to the SVP of Engineering."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-svp-briefing`

**AuthorityEffect:** `None`.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Council Surface:** `L3_logos_techne`

## Escalation Flow

```text
/techne-sprint-vp-briefing (Risk Score > 0.7)
  -> /techne-sprint-svp-briefing
  -> L3_logos_techne + Blackrod
```

## Protocol

1. **Intake Pre-Gate:** Verify `completion.md`, `devops_review.md`, `retrospective.md`, and `vp_briefing.md` via `sprint_gate_verifier --stage vp-briefing` (or inspect the `SVP_ESCALATION_REQUIRED` failure).
2. **Severity Verification:** Confirm `Risk Score > 0.7` in `vp_briefing.md` or active firewall/forgery breach (`1_issues/blackrod_action_report.md`). Expose any attempt to conceal broken tests, missing receipts, or unverified deploys.
3. **Emit Escalation Artifacts:**
   - Write `omega_engine_ppo/plans/sprints/{NNN}/1_issues/vp_escalation_to_svp.yaml`
   - Write `omega_engine_ppo/plans/sprints/{NNN}/1_issues/svp_briefing.md` with blunt executive motions for `L3_logos_techne`
   - Append the escalation entry to `omega_engine_ppo/svp_council_escalation_ledger.yaml`
4. **Verify Closure Gate:**
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage archive
   ```
