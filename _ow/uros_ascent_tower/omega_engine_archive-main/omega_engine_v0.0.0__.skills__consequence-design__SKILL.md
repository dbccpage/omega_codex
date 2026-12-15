---
name: consequence-design
description: Designs incentives, commitments, and feedback loops so behavior aligns with desired outcomes. Converts goals into measurable commitments, defines consequences (positive and negative) that are fair and blameless, and closes the loop with review cadences. Triggers on "consequence design", "incentives", "accountability", "commitments", "behavior change", "why isn't this working".
---

# Consequence Design (Incentives + Commitments + Feedback Loops)

This skill makes “culture” operational: it aligns incentives and consequences with desired behavior so the system teaches the organization quickly.

It avoids cruelty and humiliation. Consequences are **visible, proportional, and tied to outcomes**, not ego.

---

## Core Principle

**Consequences determine behavior.**  
If we dislike behavior, we either:

- misaligned incentives,
- missing feedback loops,
- or unclear commitments.

Fix the system, not the person—unless there is clear bad faith.

---

## When to Use

Use when:

- commitments slip repeatedly
- outcomes are poor despite “busy” activity
- quality/reliability regressions recur
- “ownership diffusion” persists
- teams optimize for optics over truth
- you are changing process/standards and need adoption

Do NOT use when:

- the goal is punishment for its own sake
- you lack clarity on desired outcomes (define outcomes first)

---

## Inputs (Minimum)

- Desired outcome(s) (what must change)
- Current behavior(s) and observed failure modes
- Constraints (time, budget, staffing, compliance)
- Current incentives (explicit and implicit)
- Current feedback loops (what gets measured/reviewed)
- Decision rights (who can actually change the behavior)

---

## Procedure

### Step 1) Define the Outcome (Observable)

Write outcomes as:

- metric or observable behavior
- timeframe
- acceptable error range / uncertainty
- owner of measurement

Example:

- “Reduce Sev2+ incidents from 6±1 per month to 2±1 per month over 60 days.”

### Step 2) Identify the Current Incentive Gradient

List:

- what gets rewarded (promotions, praise, attention, autonomy)
- what gets punished (extra work, blame, loss of trust)
- what is ignored (silent failure modes)

Then identify misalignments:

- rewarding speed while claiming to value quality
- rewarding “heroics” while claiming to value sustainable systems
- punishing bad news while claiming to value honesty

### Step 3) Choose Levers (Smallest Effective Change)

Consequence levers fall into five classes:

1) **Information**: dashboards, visibility, decision logs
2) **Friction**: gates, checklists, required briefs, rollout policies
3) **Ownership**: single DRI, explicit decision rights
4) **Resources**: time allocation, staffing, budget
5) **Social**: public recognition, review cadence, narrative shaping

Prefer information + ownership first; use friction sparingly; use social levers carefully.

### Step 4) Define Commitments (DRI + Date + Success Criteria)

Every commitment must include:

- DRI
- due date
- success criteria (metric/observable)
- review date
- dependencies
- rollback/escape hatch (if policy/process change)

### Step 5) Define Consequences (Fair, Proportional)

Define both:

- **Positive consequences** (reward desired behavior)
- **Negative consequences** (reduce/stop undesired behavior)

Rules:

- tie consequences to outcomes and integrity
- apply consistently
- avoid humiliation and personal attacks
- include “blameless failure” protection for good-faith attempts

Examples (healthy negatives):

- freeze risky changes until rollback and measurement exist
- require an ADR/brief before approval
- reduce WIP / re-scope commitments
- reassign ownership if there is repeated diffusion
- escalate reviews more frequently for a subsystem that keeps failing

Examples (healthy positives):

- public credit for honest reporting and good postmortems
- granting autonomy to teams with stable delivery health
- reducing process overhead when metrics are green

### Step 6) Install Feedback Loops

A consequence without a feedback loop is theater.

Define:

- what gets measured
- how often it’s reviewed
- who attends
- what actions trigger on thresholds
- how learnings update standards/skills

### Step 7) Anticipate Goodhart & Gaming

For each metric:

- list how it could be gamed
- add a counter-metric or qualitative check
- keep the loop honest

---

## Outputs (MANDATORY)

### A) Consequence Design Memo (1 page)

- Outcome to change (with uncertainty)
- Current incentives & failure modes
- Proposed levers (smallest effective set)
- Commitments (DRI + dates + success criteria)
- Consequences (positive/negative) + fairness notes
- Feedback loop design (cadence + triggers)
- Goodhart risks + counters

### B) Commitment Table

| Commitment | DRI | Due | Success Criteria | Review Date | Dependencies |
|-----------|-----|-----|------------------|-------------|--------------|

### C) Trigger Rules (if-then)

Examples:

- If change failure rate > X for 2 weeks → require rollout checklist + rollback proof
- If action slips twice → renegotiate scope or reassign DRI
- If telemetry is missing → block approval for high-risk work until instrumented

---

## Event Spine (Recommended Emits)

- COMMITMENT_CREATED / UPDATED / CLOSED
- INCENTIVE_CHANGED (policy/process change)
- REVIEW_HELD
- THRESHOLD_TRIGGERED
- ESCALATION_CREATED
- LEARNING_RECORDED

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| cc-chair | Meeting commitments → consequences |
| anti-bullshit-audit | Distortion pattern → incentive fix |
| triad-inquiry | Learning from experiments |
| cross-council-symmetry | Cross-council incentive alignment |
| blackrod-followthrough | Consequence enforcement |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, HONESTY_REQUIRED, EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, FAILURE_ACCEPTED, NO_HUMILIATION, CONSISTENCY_REQUIRED

Summary:

- RESPECT_REQUIRED
- HONESTY_REQUIRED (punishing bad news is forbidden)
- EVIDENCE_FIRST (outcomes must be measurable or explicitly uncertain)
- UNCERTAINTY_EXPLICIT (ranges/confidence for key metrics)
- FAILURE_ACCEPTED (good-faith failure protected; learning required)
- NO_HUMILIATION (consequences must be proportional and impersonal)
- CONSISTENCY_REQUIRED (apply rules uniformly; exceptions must be documented)
