--- yaml
title: ring_protocol
file_name: ring_protocol.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/ring_protocol.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Two Agents in a Ring: Handshake Protocol

This protocol turns curriculum edits into a **test-driven learning loop**.

## Roles

### Student Agent (SA)
- Generates **probes**, **failure cases**, and **STUDENT-TEST tickets**
- Runs **verification** (regression tests for learning)
- Operates in two modes:
  - **Study Mode (unison)**: requests scaffolds precisely
  - **Adversarial Mode (opposition)**: breaks the lesson intentionally to reveal weak points

### Pedagogy Agent (PA)
- Consumes tickets
- Produces **minimal patches** (rewrite + micro-checks + scaffolds)
- Ensures pedagogy hard gates pass (LOs, alignment, exercises with feedback, claim hygiene, micro-check cadence)

## Shared Artifacts
- Lesson markdown files
- Pedagogy skill (SKILL_v4)
- Student skill (student-learning)
- Tickets (see [ticket_schema.md](./ticket_schema.md))
- Optional: a `REGRESSION.md` per lesson (accumulated probes)

---

# The Loop (TDD for Learning)

## Phase 0 - Baseline
**SA** runs:
1) Pre-flight probe(s)
2) Representation transfer check
3) One independent attempt
4) Delayed retrieval (if possible)

Outputs:
- 0-N tickets
- A "baseline pass rate" (e.g., 2/5 probes pass)

## Phase 1 - Ticket Submit (SA -> PA)
SA submits tickets in canonical YAML or minimal markdown format.

**Rule:** each ticket must include:
- failing probe
- minimal fix hypothesis
- acceptance probe

## Phase 2 - Triage (PA)
PA classifies tickets in this order:
1) PREREQ (hard gate)
2) CLARITY
3) TRANSFER
4) CLAIM_HYGIENE
5) EXERCISE
6) FLOW
7) DOMAIN escalation

PA chooses a patch strategy:
- **Minimal patch first** (single insertion / rewrite)
- Escalate only if necessary

PA updates ticket status to `IN_PROGRESS`.

## Phase 3 - Patch (PA)
PA produces a patch with:
- precise insertion points using **heading anchors**
- added inline micro-check(s) if FLOW/TRANSFER related
- updated exercises with expected answer + wrong-answer feedback if EXERCISE related
- claim tags + sources footer if CLAIM_HYGIENE related
- updated alignment map references (anchors not lines)

PA marks ticket `FIXED` and provides a "Patch Note":

```markdown
[PATCH NOTE] {ticket id}
Change summary:
Anchors touched:
Micro-checks added:
Exercises changed:
Acceptance probe(s) to rerun:
```

## Phase 4 - Verify (SA)
SA reruns:
- the ticket's acceptance probe
- the regression suite (if any)
- 1-2 nearby probes to check for collateral damage

Outcomes:
- **VERIFIED**: all acceptance criteria pass
- **REOPEN**: acceptance fails; SA must update observed behavior and propose next minimal fix
- **ESCALATE**: requires domain review

## Phase 5 - Close + Record
If verified:
- ticket -> `CLOSED`
- add probes to lesson's `REGRESSION.md` (optional)
- update a "Learning Change Log" with before/after probe pass rate

---

# Message Handshake (Minimal)

## SA -> PA: Ticket Packet
```markdown
[SA->PA] Ticket packet for {lesson}
Baseline: {x}/{n} probes pass
Tickets:
- {id} {type} {severity} {anchor} - {summary}
- ...
```
Attach canonical YAML tickets.

## PA -> SA: Patch Packet
```markdown
[PA->SA] Patch packet for {lesson}
Tickets addressed: {ids}
Summary:
- {id}: {one-line fix}
Run acceptance probes:
- {id}: {prompt}
```
Attach patch notes.

## SA -> PA: Verification Report
```markdown
[SA->PA] Verification for {lesson}
Results:
- {id}: VERIFIED | REOPEN | ESCALATE
Probe notes: {what changed in learner model}
New tickets (if any): ...
```

---

# Ring Rules (Keep It Sharp)

1. **No ticket without a test.** Every complaint must be a failing probe.
2. **Minimal fix first.** Prefer insertions over rewrites unless the structure is broken.
3. **One-change patches.** PA should avoid bundling multiple conceptual changes in one patch when possible.
4. **Anchors, not line numbers.** All references must survive edits.
5. **Regression suite grows.** Each verified ticket adds at least one probe to prevent relapse.
6. **Stop condition.** When baseline probes are >=80% passing and no S0/S1 tickets remain, freeze lesson and move on.
