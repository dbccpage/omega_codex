---
name: decision-log-and-followthrough
description: Maintains an ADR-lite decision log and an action register with owners, dates, success criteria, and review checkpoints. Closes the loop: decisions become real, tracked work. Triggers on "decision log", "follow through", "action register", "what did we decide", "hold accountable".
---

# Decision Log & Followthrough

Decisions are only real if they are recorded, assigned, reviewed, and either completed or explicitly revised. This skill prevents “meeting memory loss” and eliminates ownership fog.

## When to Use
- After any SADC / executive engineering meeting
- After approving/rejecting major proposals
- When repeated discussions recur without resolution
- When projects drift or commitments slip

## Required Inputs
- Meeting topics / proposals discussed
- Any decisions made or deferred
- Any actions agreed
- Owners (DRIs) and target dates (or assign them)

If an owner/date is missing, create an action item to assign it immediately.

## Procedure
1. **Capture Decisions (ADR-lite)**
   For each decision:
   - Decision statement
   - Options considered
   - Rationale + tradeoffs
   - Evidence + uncertainty
   - Reversibility (one-way/two-way)
   - Owner + review date

2. **Capture Deferrals**
   - What blocked the decision?
   - What action unblocks it?
   - Who owns that action and by when?

3. **Action Register**
   For each action item:
   - Action
   - DRI
   - Due date
   - Success criteria (metric/observable)
   - Dependencies
   - Risk note (if applicable)

4. **Schedule Reviews**
   - Next check-in date per major decision/action
   - Escalation trigger conditions:
     - missed date without renegotiation
     - repeated deferrals
     - recurring incident tied to same root cause

5. **Close the Loop**
   - On completion, record outcome + learning
   - If outcome is failure: blameless note + control changes to prevent repetition

## Outputs (MANDATORY)
### Decision Log (ADR-lite entries)
- One entry per decision, dated and owned

### Action Register
- One row per action with DRI + due date + success criteria

### Review Plan
- What will be reviewed when, by whom, and with what evidence

## Event Spine (Recommended Emits)
- DECISION_RECORDED
- DECISION_DEFERRED
- ACTION_ITEM_CREATED / ACTION_ITEM_UPDATED / ACTION_ITEM_CLOSED
- APPROVAL / REJECTION (with reason)
- OUTCOME_RECORDED
- LEARNING_RECORDED

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-sadc | SADC meeting governance (parent) |
| architecture-governance | ADR-lite records source |
| delivery-health-audit | Health findings become actions |
| ppandt-calibration | PPandT findings become actions |
| exec-questions | Converts answers to tracked commitments |

**Family:** procurator-sadc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_OWNERSHIP_FOG, RESPECT_REQUIRED, FAILURE_ACCEPTED

Summary:
- EVIDENCE_FIRST: Decisions require evidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence for claims
- NO_OWNERSHIP_FOG: Every action has DRI + due date + success criteria
- FAILURE_ACCEPTED: Blameless; learning required
- RESPECT_REQUIRED: Professional and constructive
