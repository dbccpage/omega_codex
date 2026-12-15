---
name: delivery-health-audit
description: Audits delivery health across reliability, quality, throughput, and operability. Produces R/Y/G posture with uncertainty, top risks, and a prioritized improvement plan. Triggers on "delivery health", "engineering health", "DORA", "incident trend", "quality regression", "ops review".
---

# Delivery Health Audit

Turn engineering delivery reality into an executive-ready health view. This skill detects where outcomes are drifting, where risk is accumulating, and what to do next—using clean data and explicit uncertainty.

## When to Use
- Weekly/biweekly exec engineering review
- Post-incident trend review
- Before major launches/migrations
- When teams feel "busy" but outcomes stall

## Inputs (Use What Exists; Mark Gaps)
Prefer last 4–8 weeks of:
- Reliability: incidents, SLO/SLA adherence, error budgets, MTTR
- Quality: defect escape rate, flaky tests, rollback rate, regressions
- Throughput: lead time, deploy frequency, cycle time
- Change risk: change failure rate, % emergency changes
- Operability: on-call load, pages per engineer, toil estimates
- Security: vulnerability backlog trend, patch latency (if applicable)

If data is missing: identify as TELEMETRY_GAP and assign an action.

## Procedure
1. **Define the audit window** and baseline period for comparison.
2. **Normalize metrics** (units, definitions, team/system mapping).
3. **Compute posture** (R/Y/G) per dimension:
   - Reliability
   - Quality
   - Throughput
   - Operability
   - Security (optional if relevant)
4. **Attach uncertainty**
   - sample size, measurement error, known blind spots
   - report as ranges or confidence bands where possible
5. **Identify top constraints**
   - the few bottlenecks that explain most pain
6. **Recommend actions**
   - prioritize systemic fixes over local heroics
   - each action: DRI, due date, measurable outcome

## Outputs (MANDATORY)
### Health Scorecard (R/Y/G)
For each team/system:
- Reliability: R/Y/G + evidence + uncertainty
- Quality: R/Y/G + evidence + uncertainty
- Throughput: R/Y/G + evidence + uncertainty
- Operability: R/Y/G + evidence + uncertainty
- Security: R/Y/G + evidence + uncertainty (if applicable)

### Top 3 Risks + Mitigations
- Risk statement
- Evidence
- Confidence / uncertainty
- Mitigation plan + DRI + date

### Improvement Plan (P1/P2/P3)
- P1: next 1–2 weeks
- P2: next sprint
- P3: backlog
Each item includes success criteria (metric/observable).

## Anti-Theater Rules
- No "green" without evidence.
- No blame. Failure is allowed; repeat failure without learning is not.
- If metrics are noisy, say so and provide ranges/assumptions.

## Event Spine (Recommended Emits)
- DELIVERY_HEALTH_REPORT_CREATED
- TELEMETRY_GAP_FOUND
- ACTION_ITEM_CREATED
- RISK_UPDATED

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-sadc | SADC meeting governance (parent) |
| architecture-governance | Architecture decisions affecting delivery |
| ppandt-calibration | Organizational health complementing delivery health |
| exec-questions | Questioning toolkit for health reviews |
| decision-log-and-followthrough | Action tracking from health findings |

**Family:** procurator-sadc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_OWNERSHIP_FOG, FAILURE_ACCEPTED, NO_STATUS_THEATER

Summary:
- EVIDENCE_FIRST: No "green" without evidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence required
- FAILURE_ACCEPTED: Blameless; learning required
- NO_STATUS_THEATER: Reality over appearance
- NO_OWNERSHIP_FOG: Every action has DRI + date
