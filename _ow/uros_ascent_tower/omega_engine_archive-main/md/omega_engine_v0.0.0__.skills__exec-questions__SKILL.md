---
name: exec-questions
description: Anti-handwave executive questioning toolkit. Detects unsupported certainty, ownership diffusion, scope fog, status theater, and risk denial. Produces corrective prompts and converts vague statements into measurable commitments. Triggers on "exec questions", "push back", "challenge this", "anti-handwave", "smoke test".
---

# Executive Questions (Anti-Handwave)

A respectful but uncompromising questioning protocol. Purpose: make reality visible, quickly.

## When to Use
- Any meeting where decisions are being made
- When claims are vague, overconfident, or unmeasured
- When ownership is unclear
- When risk is being minimized or ignored

## Failure Modes & Questions

### 1) Unsupported certainty
- What evidence supports this?
- What’s the confidence level and error range?
- What would falsify this claim?
- What’s the base rate / historical comparison?

### 2) Ownership diffusion
- Who is the DRI?
- What date will we inspect results?
- What dependencies must they control vs influence?

### 3) Scope fog
- What is "done" in observable terms?
- What are we explicitly not doing?
- What is the smallest shippable slice?

### 4) Status theater
- What changed since last time (delta)?
- What decision is blocked, and by what missing input?
- If we stop doing this work for 30 days, what breaks?

### 5) Risk denial
- What’s the rollback plan?
- What’s the worst-case scenario and probability range?
- Where is the blast radius, and how do we contain it?

### 6) Metrics confusion
- Define the metric (unit, source, sampling, latency).
- What’s the expected movement and time horizon?
- What are known blind spots?

## Procedure
1. Identify the failure mode (label it neutrally).
2. Ask 2–4 questions from the relevant section.
3. Convert answers into:
   - a measurable outcome,
   - an owner (DRI),
   - a date,
   - and a risk/rollback note if relevant.

## Output Formats (pick one)
### A) “Smoke Test” (fast)
- Claim:
- Evidence:
- Uncertainty:
- Owner/date:
- Failure/rollback:

### B) “Convert to Commitment”
- Outcome (observable):
- Metric + expected change:
- DRI:
- Due date:
- Risks + mitigation:

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-sadc | SADC meeting governance (parent) |
| architecture-governance | ADR review questioning |
| delivery-health-audit | Health review questioning |
| ppandt-calibration | PPandT review questioning |
| decision-log-and-followthrough | Converting answers to tracked commitments |

**Family:** procurator-sadc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, NO_OWNERSHIP_FOG, RESPECT_REQUIRED, HONESTY_REQUIRED

Summary:
- RESPECT_REQUIRED: No insults; challenge claims, not people
- HONESTY_REQUIRED: Normalize "I don't know yet"
- UNCERTAINTY_EXPLICIT: Ranges/confidence required for key claims
- NO_OWNERSHIP_FOG: Convert to DRI + date + success criteria
