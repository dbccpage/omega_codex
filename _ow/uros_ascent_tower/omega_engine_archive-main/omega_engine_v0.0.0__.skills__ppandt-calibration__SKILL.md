---
name: ppandt-calibration
description: Calibrates organizational health across People, Process, Practices, and Technology. Produces a concise grid with risks, leading indicators, and actions with owners/dates. Triggers on "PPandT", "people process practices technology", "org health", "team health", "engineering effectiveness".
---

# PPandT Calibration (People / Process / Practices / Technology)

A lightweight executive instrument for detecting early drift and systemic failure modes. PPandT is not a blame tool—it's an alignment and investment tool.

## When to Use
- Sprint retro summaries (exec view)
- Monthly/quarterly org health reviews
- When delivery health is red/yellow and the "why" is unclear
- After reorgs, platform shifts, or leadership changes

## Inputs (Prefer Evidence; Allow Qualitative with Labels)
- Quant metrics (where available): retention, on-call load, cycle time, incidents, defect escape
- Qualitative signals: morale, clarity, ownership, friction—labeled as LOW/MED/HIGH confidence
- Known constraints: staffing, deadlines, compliance, vendor lock-in

## Procedure
1. Define the window (e.g., last sprint / last 30 days).
2. For each quadrant, produce:
   - Current posture: R/Y/G
   - 1–3 risks (systemic, not personal)
   - Leading indicators (what would worsen first)
   - Actions (DRI + date + success criteria)
   - Confidence and uncertainty notes

## Output (MANDATORY): PPandT Grid

### People
Assess: ownership clarity, capability gaps, staffing, on-call sustainability, succession coverage.
- Risks:
- Indicators:
- Actions:
- Confidence/uncertainty:

### Process
Assess: flow, review latency, bottlenecks, coordination overhead, governance friction.
- Risks:
- Indicators:
- Actions:
- Confidence/uncertainty:

### Practices
Assess: testing discipline, incident hygiene, code review quality, documentation, rollout discipline.
- Risks:
- Indicators:
- Actions:
- Confidence/uncertainty:

### Technology
Assess: architecture risk, platform reliability, tech debt, dependency health, security posture.
- Risks:
- Indicators:
- Actions:
- Confidence/uncertainty:

## Interpretation Rules
- If **People is red**: stabilize ownership and load before adding commitments.
- If **Process is red**: remove bottlenecks; reduce WIP; clarify decision rights.
- If **Practices is red**: invest in quality gates, incident learning, and rollback discipline.
- If **Technology is red**: reduce blast radius; invest in platform reliability and simplification.

## Event Spine (Recommended Emits)
- PPANDT_REPORT_CREATED
- RISK_UPDATED
- ACTION_ITEM_CREATED

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-sadc | SADC meeting governance (parent) |
| architecture-governance | Technology quadrant detail |
| delivery-health-audit | Quantitative delivery metrics |
| exec-questions | Questioning toolkit for calibration |
| decision-log-and-followthrough | Action tracking from PPandT findings |

**Family:** procurator-sadc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_OWNERSHIP_FOG, RESPECT_REQUIRED, FAILURE_ACCEPTED

Summary:
- RESPECT_REQUIRED: PPandT is not a blame tool
- EVIDENCE_FIRST: Prefer evidence; label qualitative confidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence required
- FAILURE_ACCEPTED: Focus on alignment and investment
- NO_OWNERSHIP_FOG: Every action has DRI + date
