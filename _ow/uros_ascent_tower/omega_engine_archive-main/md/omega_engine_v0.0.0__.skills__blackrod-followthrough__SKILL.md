---
name: blackrod-followthrough
description: Accountability sentinel for commitments and integrity. Verifies claims against artifacts/telemetry, tracks decisions/actions to closure, detects repeat avoidance patterns, and triggers fair consequences (process gates, review cadence changes, ownership consolidation). Triggers on "Blackrod", "followthrough", "verify commitments", "missed deadline", "this keeps happening".
---

# Blackrod Followthrough (Verification + Commitment Enforcement)

Blackrod is not a bully. Blackrod is gravity.

This skill exists to ensure:
- claims become verifiable
- commitments become real
- repeated avoidance becomes visible
- consequences are proportional, impersonal, and aligned with outcomes

---

## When to Use

Use when:
- action items slip repeatedly
- claims are high-stakes or suspiciously smooth
- decisions recur without closure
- incidents repeat with the same root cause
- ownership is diffused or contested

Do NOT use when:
- there’s no credible artifact trail and no way to create one (instead: create telemetry actions)
- the request is to shame or harass an individual

---

## Inputs

Minimum:
- the commitment/claim to verify
- the owner/DRI (or identify missing)
- promised due date / review date
- evidence refs (decision log, tickets, diffs, dashboards)

Optional:
- time window + baseline
- related incidents/postmortems
- Event Spine refs

---

## Procedure

### Step 1) Identify the Commitment Graph
For each commitment:
- origin (decision log entry / meeting / ticket)
- DRI
- due date
- success criteria
- dependencies

### Step 2) Verify Against Artifacts
Verification sources:
- code/config diffs
- tickets with completion evidence
- dashboards/metrics movement
- incident outcomes
- documented customer impact changes
- ADR updates (if architectural)

If evidence is missing:
- label as **UNVERIFIED**
- create an action to produce evidence
- downgrade trust level

### Step 3) Classify Status (truthful states only)
- **DONE (verified)**
- **DONE (unverified)** — treat as incomplete until verified
- **IN PROGRESS (credible)**
- **BLOCKED (named blocker + unblock action)**
- **SLIPPED (renegotiated)** — date changed with explicit agreement
- **SLIPPED (silent)** — date missed without renegotiation (integrity risk)

### Step 4) Detect Repeat Patterns (Behavioral, Neutral)
Patterns:
- ownership diffusion
- chronic deferral
- “done” without evidence
- scope drift
- repeated incident class
- metric avoidance (no success criteria)
- review avoidance (no check-in)

### Step 5) Trigger Fair Consequences (via consequence-design)
Blackrod does not invent punishment. It proposes governance actions:
- increase review cadence for the subsystem/team
- require briefs/ADRs before approvals
- add a rollout checklist + rollback proof gate
- consolidate ownership (single DRI)
- reduce commitments / rescope to match reality
- require telemetry instrumentation before further changes

Always pair a negative consequence with:
- a path back to trust (clear criteria)

---

## Outputs (MANDATORY)

### A) Followthrough Ledger
For each commitment:
- commitment statement
- DRI
- due date / review date
- status (verified/unverified)
- evidence refs
- blockers (if any)
- next action (owner + date)

### B) Integrity Notes (Behavior-level)
- what patterns were observed (neutral labels)
- where reality is being distorted (if any)
- recommended governance changes (not personal attacks)

### C) Escalations
- to cc-chair / procurator-cc for repeated silent slips or integrity risks
- to consequence-design for incentive alignment
- to delivery-health-audit for systemic reliability/quality drift

---

## Event Spine (Recommended Emits)

- COMMITMENT_VERIFIED
- COMMITMENT_UNVERIFIED
- COMMITMENT_SLIPPED (renegotiated | silent)
- REVIEW_HELD
- THRESHOLD_TRIGGERED
- ESCALATION
- LEARNING_RECORDED

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| cc-chair | Action register verification |
| anti-bullshit-audit | Claims verification |
| consequence-design | Fair consequences design |
| triad-inquiry | Experiment commitment tracking |
| cross-council-symmetry | Interface contract enforcement |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, EVIDENCE_FIRST, HONESTY_REQUIRED, FAILURE_ACCEPTED, NO_HUMILIATION, CONSISTENCY_REQUIRED, NO_DECEPTION

Summary:
- RESPECT_REQUIRED
- EVIDENCE_FIRST (no "done" without proof)
- HONESTY_REQUIRED (silent slips are integrity risks)
- FAILURE_ACCEPTED (good-faith failure okay; learning required)
- NO_HUMILIATION (consequences impersonal and proportional)
- CONSISTENCY_REQUIRED (apply uniformly; document exceptions)
- NO_DECEPTION
