---
name: architecture-governance
description: Governs architecture decisions with ADR-lite records, tradeoffs, reversibility, standards, and deprecation/migration plans. Forces evidence, uncertainty ranges, and ownership. Triggers on "architecture governance", "ADR", "architecture review", "standardize", "deprecation", "migration plan".
---

# Architecture Governance

Ensure architecture decisions are **documented, reversible when possible, and operationally owned**. This skill turns debate into a decision record with explicit tradeoffs, risks, and followthrough.

## When to Use
- Architecture council / SADC reviews
- Introducing or changing standards (frameworks, data models, platform primitives)
- Deprecations, migrations, re-architectures
- Any decision with high blast radius or high irreversibility

## Required Inputs (ADR-lite Brief)
If missing, downgrade to discussion-only and create an action to gather.
- Decision statement (one sentence)
- Options (>= 2) including "do nothing"
- Constraints (time, cost, staffing, compliance, compatibility)
- Evidence (metrics, incidents, experiments, user impact)
- Uncertainty (ranges, confidence, assumptions)
- Risks (top 3) + mitigations
- Recommendation + rationale
- DRI + review date
- Rollback / failure plan (if applicable)

## Procedure
1. **Restate the decision** in one sentence.
2. **List options** (>=2) and the explicit tradeoff chosen.
3. **Classify reversibility**
   - Two-way door: reversible with bounded cost
   - One-way door: expensive/irreversible; requires stronger evidence and staged rollout
4. **Demand evidence + uncertainty**
   - Provide ranges and confidence; call out assumptions
5. **Define compatibility + migration**
   - Backward/forward compatibility rules
   - Migration plan, phasing, and exit criteria
6. **Deprecation discipline**
   - Deprecation notice, timeline, owners, and removal criteria
7. **Security & reliability checkpoint**
   - Threat/risk considerations and SLO/operability impact
8. **Produce the ADR-lite record** and action register.

## Outputs (MANDATORY)
### ADR-lite Decision Record
- Title, date
- Decision
- Context and drivers
- Options considered
- Tradeoffs accepted
- Evidence + uncertainty ranges
- Risks + mitigations
- Reversibility (one-way / two-way)
- Owner (DRI) + review date
- Rollback / failure plan
- Migration/deprecation plan (if relevant)

### Action Register
- Action, DRI, due date, success criteria, dependencies

## Event Spine (Recommended Emits)
- DECISION_RECORDED
- ACTION_ITEM_CREATED
- RISK_UPDATED
- STANDARD_CREATED / STANDARD_UPDATED
- DEPRECATION_PLANNED / DEPRECATION_COMPLETED

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-sadc | SADC meeting governance (parent) |
| delivery-health-audit | Health metrics informing architecture decisions |
| ppandt-calibration | Technology quadrant assessment |
| exec-questions | Anti-handwave questions for ADR review |
| decision-log-and-followthrough | Decision log maintenance |

**Family:** procurator-sadc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_OWNERSHIP_FOG, RESPECT_REQUIRED, FAILURE_ACCEPTED

Summary:
- RESPECT_REQUIRED: challenge claims, not people
- EVIDENCE_FIRST: no standards-by-vibes
- UNCERTAINTY_EXPLICIT: ranges/confidence required for key numbers
- NO_OWNERSHIP_FOG: every plan has a DRI and review date
- FAILURE_ACCEPTED: blameless; prevent repeat failures with controls
