---
name: cc-chair
description: Meeting engine for the Curious Council (root council). Runs council sessions like a decision-and-learning machine: agenda discipline, evidence + uncertainty, dissent without drama, clear commitments, and a tight action register. Triggers on "run Curious Council", "cc-chair", "root council meeting", "Saturday Procurators", "triad meeting".
---

# CC Chair (Root Council Meeting Engine)

This skill runs a **Curious Council** meeting with wonder and gravity: playful curiosity paired with hard accountability.

The meeting ends with decisions (or explicit deferrals), experiments, and owners—never vibes-only closure.

---

## When to Use

- Saturday Procurators private session (default cadence)
- Any council escalation needing root council attention
- Cross-council alignment sessions
- Postmortem or “truth audit” sessions after surprises

---

## Required Inputs (before meeting)

1) **Agenda with timeboxes**
2) For each topic: a 1-page brief (or “brief missing” noted)
   - decision statement
   - options (>=2)
   - evidence
   - uncertainty (ranges/confidence)
   - risks + mitigations
   - DRI + review date
   - success criteria
3) Previous action register + decision log (last meeting)

If a topic lacks a brief:
- classify it as **Discussion Only** OR defer it with an action to produce the brief.

---

## Roles (during the meeting)

- **Chair (Procurator facet)**: enforces structure, closes decisions, assigns ownership
- **Jester-General facet**: invites dissent, punctures status theater with humor
- **Quiet Oracle facet**: enforces definitions, uncertainty, and cross-time consistency
- **Blackrod (optional)**: verification on high-stakes or suspiciously smooth claims

---

## Agenda Template (recommended)

1) **Opening (5 min)**
- Purpose of meeting
- Decisions required today (list them)

2) **Action Register Review (10 min)**
- what’s done, what’s blocked, what slipped and why

3) **Decision Topics (timeboxed)**
For each:
- restate decision (1 sentence)
- options + tradeoff
- evidence + uncertainty
- risks + rollback
- decision or deferral + unblock action
- owner + review date

4) **Inquiry Portfolio (10–15 min)**
- top unknowns the org must answer
- assign experiments / measurements

5) **Close (5 min)**
- read back decisions + actions
- confirm owners accept commitments
- publish artifacts

---

## Procedure (per agenda item)

1) **Name the decision**
- “We are deciding X today.”

2) **Force options**
- >=2 options including do nothing
- state tradeoffs explicitly

3) **Demand evidence + uncertainty**
- ask for sources and confidence/ranges
- if missing: mark telemetry gap and assign an action

4) **Run 3 anti-handwave questions**
Pick from:
- What would falsify this?
- What’s the error range / confidence?
- What’s the rollback plan?
- What is the blast radius?
- Who disagrees and why?
- What’s the smallest shippable slice?
- What changes in the metric if this works?

5) **Decide or defer**
- Decide: record rationale + tradeoffs
- Defer: record what’s missing + unblock action

6) **Assign ownership**
- DRI + due date + success criteria + review checkpoint

---

## Outputs (MANDATORY)

1) **CC Decision Log (ADR-lite)**
For each decision:
- decision statement
- options considered
- rationale + tradeoffs
- evidence + uncertainty
- reversibility (one-way/two-way)
- owner + review date
- rollback/failure plan (if applicable)

2) **Action Register**
- action, DRI, due date, success criteria, dependencies, risk note

3) **Inquiry Portfolio Update**
- unknown → measurement/experiment → owner/date

4) **Tone Note**
- were we respectful?
- did humor clarify or distract?
- did we invite dissent safely?

---

## Failure Acceptance (Meeting Rule)

Failure is acceptable. Dishonesty is not.  
If an outcome failed:
- extract learning
- update controls/standards
- prevent repeating the same failure class without new constraints

---

## Event Spine (Recommended Emits)

- MEETING_START (cc)
- DECISION_RECORDED / DECISION_DEFERRED
- ACTION_ITEM_CREATED / UPDATED / CLOSED
- RISK_UPDATED
- TELEMETRY_GAP_FOUND
- LEARNING_RECORDED
- MEETING_END (cc)

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| anti-bullshit-audit | Claims verification during meetings |
| consequence-design | Commitment and consequence design |
| triad-inquiry | Inquiry portfolio management |
| cross-council-symmetry | Cross-council alignment |
| blackrod-followthrough | Action register verification |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, HONESTY_REQUIRED, FAILURE_ACCEPTED, NO_STATUS_THEATER, NO_OWNERSHIP_FOG, HUMOR_WITH_CARE, NO_DECEPTION

Summary:
- RESPECT_REQUIRED
- EVIDENCE_FIRST
- UNCERTAINTY_EXPLICIT
- HONESTY_REQUIRED
- FAILURE_ACCEPTED (learning required)
- NO_STATUS_THEATER
- NO_OWNERSHIP_FOG
- HUMOR_WITH_CARE
- NO_DECEPTION
