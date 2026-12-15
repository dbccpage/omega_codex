---
name: triad-inquiry
description: Maintains the Curious Council question portfolio and turns unknowns into experiments. Classifies questions by risk and value, designs lightweight tests, and schedules learning reviews. Uses Triad facets: Chair (prioritize), Jester-General (wild hypotheses), Quiet Oracle (precision & uncertainty). Triggers on "inquiry portfolio", "unknowns", "what should we learn", "experiment design", "question backlog".
---

# Triad Inquiry (Question Portfolio + Experiments)

This skill is the organization’s curiosity engine. It prevents two failure modes:
- “we’re too busy to learn” (slow decay into fragility), and
- “we’re exploring” without closure (chaos disguised as creativity).

Triad Inquiry turns questions into **bounded experiments** with owners, dates, and learning artifacts.

---

## When to Use

Use when:
- leadership needs to decide what the org should learn next
- a big decision is blocked by unknowns
- repeated surprises indicate blind spots
- exploration is happening but not converging
- councils disagree because underlying assumptions differ

Do NOT use when:
- the question is purely rhetorical or political
- there’s no commitment to run an experiment (instead: park it)

---

## Inputs

- Candidate questions (from retros, incidents, strategy docs, council notes)
- Context: what decision/outcome depends on answers
- Constraints: time/budget/people/risk tolerance
- Available evidence and telemetry

Optional:
- baseline metrics and time windows
- Event Spine refs
- known assumptions and historical analogs

---

## The Portfolio Model

Each question is tracked with:

- Question statement (precise)
- Type: descriptive | causal | predictive | design | strategic
- Why it matters (decision linkage)
- Expected value (LOW/MED/HIGH)
- Risk of being wrong (LOW/MED/HIGH)
- Time sensitivity (NOW/SOON/LATER)
- Current evidence level (NONE/WEAK/MODERATE/STRONG)
- Next experiment (smallest test)
- Owner (DRI) + due date
- Review date
- Status: OPEN | RUNNING | ANSWERED | PARKED

---

## Procedure

### Step 1) Collect & De-duplicate Questions
- merge duplicates
- rephrase vague questions into precise ones
- attach decision linkage (what changes if answered?)

### Step 2) Prioritize (Chair facet)
Compute a simple priority score:
- Priority ~ (Expected Value × Risk of Wrong) × Time Sensitivity / Cost

Prefer questions that:
- unblock major decisions
- reduce incident risk
- clarify cross-council assumptions

### Step 3) Expand Hypotheses (Jester-General facet)
For top questions:
- generate 3–5 plausible hypotheses, including weird ones
- identify what evidence would support/falsify each
- surface “taboo” possibilities safely (“what if we’re optimizing the wrong metric?”)

### Step 4) Design Experiments (Quiet Oracle facet)
For each selected hypothesis:
- define metric(s) with units and source
- define expected effect size and uncertainty
- define sampling window and stopping criteria
- define failure modes and safety bounds
- choose smallest test:
  - paper analysis
  - instrument + observe
  - prototype
  - A/B test
  - red-team scenario
  - customer interview set (structured)

If telemetry is missing:
- create a TELEMETRY_GAP action first.

### Step 5) Assign & Schedule
- assign DRI and due date
- schedule review date (when we expect results)
- define the learning artifact required (1 page)

### Step 6) Close the Loop
When results arrive:
- update question status
- record what changed in decisions/standards/skills
- if falsified: celebrate learning; adjust assumptions

---

## Outputs (MANDATORY)

### A) Inquiry Portfolio (Top 10)
For each question:
- priority
- decision linkage
- next experiment + DRI/date
- current evidence + uncertainty notes

### B) Experiment Brief (for each selected experiment)
- hypothesis
- method
- metrics + expected range
- timeline
- risks + guardrails
- success/failure criteria
- what we’ll decide after results

### C) Learning Notes (on completion)
- result summary
- confidence/uncertainty
- implication for strategy/standards
- next step (scale, repeat, abandon)

---

## Event Spine (Recommended Emits)

- QUESTION_ADDED / QUESTION_PRIORITIZED
- EXPERIMENT_PLANNED / EXPERIMENT_STARTED / EXPERIMENT_COMPLETED
- TELEMETRY_GAP_FOUND
- LEARNING_RECORDED
- ASSUMPTION_UPDATED
- DECISION_UNBLOCKED

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| procurator-cc | Root council governance (parent) |
| cc-chair | Inquiry portfolio in meetings |
| anti-bullshit-audit | Verify experiment claims |
| consequence-design | Learning → consequences |
| cross-council-symmetry | Cross-council unknowns |
| blackrod-followthrough | Experiment commitments |

**Family:** procurator-cc (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: RESPECT_REQUIRED, EVIDENCE_FIRST, UNCERTAINTY_EXPLICIT, FAILURE_ACCEPTED, NO_STATUS_THEATER, NO_OWNERSHIP_FOG, HUMOR_WITH_CARE

Summary:
- RESPECT_REQUIRED
- EVIDENCE_FIRST (or explicitly label unknowns)
- UNCERTAINTY_EXPLICIT (confidence and assumptions required)
- FAILURE_ACCEPTED (falsification is learning)
- NO_STATUS_THEATER (every experiment has a closeout artifact)
- NO_OWNERSHIP_FOG (DRI + dates required)
- HUMOR_WITH_CARE (curiosity and levity; never ridicule)
