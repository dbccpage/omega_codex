--- yaml
title: ticket_schema
file_name: ticket_schema.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/ticket_schema.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Shared Ticket Schema (Student <-> Pedagogy Ring)

This schema is intentionally **small, testable, and automatable**. Every ticket must include a **minimal failing test** (probe) and an **acceptance test** (probe that must pass after the fix).

## Ticket Types

- **PREREQ**: missing definition, missing bridge concept, violated dependency chain
- **CLARITY**: ambiguous wording, overloaded sentence, missing signpost, confusing notation
- **TRANSFER**: learner cannot convert between representations (words<->equations, claim<->argument map, concept<->code/tests)
- **CLAIM_HYGIENE**: claim type unclear; missing caveat; missing sources footer for physics/math/comp claims
- **EXERCISE**: exercise unclear; lacks expected answer; lacks wrong-answer feedback; difficulty jump
- **FLOW**: missing micro-check cadence; learner confusion spiral; feedback too sparse
- **DOMAIN**: requires escalation (physics/math/philosophy/cog-sci/comp)

## Severity

- **S0**: blocks understanding; cannot proceed (hard gate failure)
- **S1**: high impact confusion or misconception risk
- **S2**: medium; reduces learning efficiency
- **S3**: low; polish / clarity

### Typical Severity–Type Mapping

These mappings are **guidelines**, not hard rules. Use your judgment based on how much the issue blocks or distorts learning.

| Ticket type     | Typical severities | Notes                                                                 |
|-----------------|--------------------|-----------------------------------------------------------------------|
| **PREREQ**      | **S0–S1**          | Hard-gate missing concepts/definitions are S0; softer gaps may be S1. |
| **CLARITY**     | **S0–S2**          | If wording/notation blocks understanding entirely, treat as S0; otherwise S1–S2 depending on impact. |
| **TRANSFER**    | **S1–S2**          | Usually does not hard-block entry, but can cause major misconceptions (S1) or inefficiency (S2). |
| **CLAIM_HYGIENE** | **S1–S3**        | High risk of misconception or misuse is S1; missing polish/sourcing is S2–S3. |
| **EXERCISE**    | **S1–S2**          | Broken or misleading exercises that derail learning are S1; milder issues are S2. |
| **FLOW**        | **S1–S3**          | Severe pacing/feedback issues that cause confusion spirals are S1; otherwise S2–S3. |
| **DOMAIN**      | **S1–S3**          | Depends on impact of the domain-level issue; use S1 if it risks serious misunderstanding. |

In other documents (e.g., ring protocol and runner), references to **“hard gate”** conditions should be treated as **S0** severity under this schema.
## Canonical Ticket (YAML)

```yaml
id: STUDENT-TEST-000.04-003   # stable, unique
lesson: "000.04_time_as_algorithm"
scope: "Representation Switch: Pachner moves"
type: TRANSFER
severity: S1
stage: "Step 2.6 Representation & Transfer"   # from pedagogy skill
claim_tags: ["Derivation"]                     # optional; if relevant
summary: "Learner can read Pachner move text but cannot predict an invariant or translate to a diagram."
evidence:
  quote: "Pachner moves preserve topology but not geometry."
  anchor: "Pachner Moves and Invariants"       # heading/anchor, not line number
failing_test:                                  # minimal test that currently fails
  kind: "probe"
  prompt: "Given a 2-3 move sequence, name one invariant and explain why it remains unchanged."
  expected: "Mentions Euler characteristic / homotopy type / topology invariant; justification references bistellar flip preserving triangulation equivalence."
  observed: "Mentions volume/angles; no invariant; justification repeats words."
acceptance_test:                               # must pass after fix
  kind: "probe"
  prompt: "Name a topological invariant preserved by Pachner moves and a geometric quantity not preserved."
  pass_criteria: "Correct invariant + correct non-invariant + one-sentence rationale."
root_cause_hypothesis: "Missing worked example + missing inline micro-check forcing transfer."
minimal_fix:                                   # smallest patch that should work
  change: "Add a worked example with diagram and an inline micro-check: 'Which of these is invariant?'"
  location: "After 'Pachner Moves and Invariants' paragraph."
regression_suite:                              # optional: additional tests to prevent relapse
  - prompt: "Translate: 'preserve topology' into a concrete property of the complex."
    pass_criteria: "Mentions equivalence class under bistellar moves."
metadata:
  created_by: "student"
  created_at: "2026-01-30"
  version: 1
  status: "OPEN"   # OPEN | IN_PROGRESS | FIXED | VERIFIED | CLOSED | ESCALATED
```

## Minimal Ticket (Markdown)

Use this when speed matters.

```markdown
[STUDENT-TEST] {lesson} #{n}
Type: PREREQ|CLARITY|TRANSFER|CLAIM_HYGIENE|EXERCISE|FLOW|DOMAIN
Severity: S0-S3
Anchor: {heading/section}
Issue: {one sentence}

Failing probe:
- Prompt:
- Expected:
- Observed:

Minimal fix:
- Change:
- Location:

Acceptance probe:
- Prompt:
- Pass criteria:
```

## Notes

- Prefer **heading anchors** over line numbers.
- If the issue touches physics/math/comp factual claims, include a **Sources / Further Reading** footer requirement in `minimal_fix`.
- If the issue is about flow, the failing probe should be an **inline micro-check** that currently doesn't exist or fails repeatedly.
