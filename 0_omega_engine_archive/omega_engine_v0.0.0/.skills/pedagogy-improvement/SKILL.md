---
name: pedagogy-improvement
description: Structured evaluation rubric and improvement workflow for educational content. Use when reviewing lessons, sections, or handouts for clarity, accuracy, prerequisite compliance, and learning effectiveness.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: education
  uros_mapping: UROS-8
  families: [education]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# Pedagogy Improvement Skill (v4)

Evaluate educational content against a 5-dimension rubric and propose specific improvements, with extra checks for **math, physics, philosophy, cognitive science, and computation**. Includes thinker-to-check mapping for grounded pedagogical decisions.

## When to Activate

- Reviewing lesson sections for quality
- Checking prerequisite chains across lessons
- Validating content before publication
- Improving existing content based on feedback
- Designing exercises that produce insight and flow

## Definition of Done (Hard Gates)

Even if the weighted score is high, flag **NEEDS WORK** if any of these are missing:

1. **Learning objectives** are stated (3 max) and are testable (verbs like *define, derive, implement, predict*).
2. **Objective → practice alignment** exists (each objective is assessed by at least one exercise/check).
3. **Exercises include feedback** (expected answer or rubric + at least one common wrong answer).
4. **No PREREQUISITE_VIOLATION** (or every violation is explicitly marked as *(preview)* and mapped).
5. **Accessibility pass**: terminology density, chunking, and formatting are readable for the target audience.
6. **Micro-check cadence** exists: at least one **inline check every 2–5 minutes** (not only end-of-lesson exercises). *(NEW in v4)*
7. **Claim hygiene**: non-trivial claims are tagged (Definition / Empirical / Derivation / Interpretation-dependent / Metaphor / Speculative) and **physics-touching claims** include a minimal **Sources / Further Reading** footer. *(NEW in v4)*
8. **Stable alignment references**: alignment maps refer to **section headings/anchors**, not mutable line numbers. *(NEW in v4)*
9. **For math/physics**: at least one **worked example → faded example → independent attempt** sequence.
10. **For philosophy**: at least one **argument map** (premises → conclusion) + one **objection test**.
11. **For computation**: at least one **runnable artifact** (code/pseudocode) + one **debug/edge-case check**.

## 5-Dimension Evaluation Rubric

| Dimension | Weight | Focus |
|-----------|--------|-------|
| **Clarity** | 30% | Can target audience understand without external references? |
| **Accuracy** | 25% | Are claims factually correct and physics-safe? |
| **Prerequisites** | 20% | Are all terms introduced before use? |
| **Engagement** | 15% | Does content have anchors + actionable exercises? |
| **Atomicity** | 10% | Is section <= 15 min and micro-segment ready? |

### Scoring Guide

For each dimension, score 1-5:

**Clarity (30%)**
- 1: Jargon undefined, target audience lost
- 2: Some terms unclear, requires external lookup
- 3: Mostly clear, minor confusions
- 4: Clear to target audience
- 5: Crystal clear, no ambiguity

**Accuracy (25%)**
- 1: Factual errors present
- 2: Significant imprecisions
- 3: Minor imprecisions, physics-safe
- 4: Accurate with proper caveats
- 5: Rigorous, well-sourced

**Prerequisites (20%)**
- 1: Terms used before defined
- 2: Multiple gaps in prerequisite chain
- 3: Some gaps, but recoverable
- 4: Chain mostly complete
- 5: All concepts introduced before use

**Engagement (15%)**
- 1: Abstract only, no anchors
- 2: Anchor present but weak
- 3: Good anchor, exercises need work
- 4: Strong anchor, actionable exercises
- 5: Compelling anchor, exercises reinforce perfectly

**Atomicity (10%)**
- 1: Section > 30 min
- 2: Section 20-30 min
- 3: Section 15-20 min
- 4: Section 10-15 min
- 5: Section <= 10 min, micro-segment ready

### Thresholds

- **Pass**: Overall >= 3.0 AND no dimension < 2.0
- **Excellence**: Overall >= 4.0 AND all dimensions >= 3.0
- **Reject**: Overall < 2.5 OR any dimension = 1

## Review Workflow

### Step 0: Learning Objectives & Alignment

Write 1–3 learning objectives (LOs). Each must be measurable.

**Template**
- LO1: The learner can **{verb}** {thing} (under {constraints}).
- LO2: ...
- LO3: ...

Then build an alignment map. Every LO must be checked at least once.

| Learning Objective | Where taught (section heading) | Where checked (exercise/check) | Pass criteria |
|---|---|---|---|
| LO1 | | | |
| LO2 | | | |
| LO3 | | | |

If an LO has no check, the section is **NEEDS WORK** (hard gate).

**Reference rule (v4):** use **section headings/anchors** (e.g., "Representation Switch: Words↔Equations"), not line numbers, so the map stays stable across edits.

### Step 0.5: Diagnostic Probe (Signal → Target)

Before full teaching, add a fast probe to measure whether the incoming "signal" will be relevant.

Pick **one** (1–2 minutes):
- **Prediction**: "What do you think will happen if ___? Why?"
- **Discrimination**: choose which of 3 statements is true (two plausible distractors).
- **Construct**: "Write the simplest example that satisfies ___."
- **Explain**: "In one sentence, what does ___ mean?"

**Rule:** If the probe fails, do not push more signal. Add **scaffolding** (definitions, a worked example, a simpler subproblem) and re-probe.

### Step 0.6: Inline Micro-Checks (Cadence Control) *(NEW in v4)*

Design the section so the learner can **check understanding every 2–5 minutes**.

Add 1–3 inline checks inside the exposition (not only at the end). Pick from:
- **Translate**: "Put this equation/claim into plain words."
- **Discriminate**: "Which statement is true? (two plausible distractors)"
- **Predict**: "Before we compute, what should increase/decrease if ___ changes? Why?"
- **Invariant / Limiting case**: "What stays the same?" / "What happens as x → 0 or ∞?"
- **Counterexample**: "Find an example that breaks the naive rule."
- **One-step derivation**: "Fill in the missing step; name the rule used."

**Rule:** if many learners miss the same micro-check, add a scaffold immediately before it and re-test.

**Placement guideline**: Insert micro-checks after each major concept block (~3-5 paragraphs), not at the very end.

### Step 1: Initial Scan

Read the content file and identify:
1. Target audience (implied or stated)
2. Big idea (should be one sentence)
3. Lexicon terms used
4. Physical anchors present
5. Exercises included
6. Estimated reading time

### Step 2: Score Each Dimension

For each dimension, provide:
- Score (1-5)
- Evidence (specific section references)
- Issues found (if score < 4)
- Recommended fixes

### Step 2.5: Evidence & Claim Typing *(UPDATED in v4)*

For any non-trivial claim, label it and verify it matches its evidence level.

**Claim types (use inline tags):**
- *(Definition)* — agreed meaning; should match lexicon
- *(Empirical)* — experimental/observational; cite source or qualify
- *(Derivation)* — follows from prior statements; show steps or reference
- *(Interpretation-dependent)* — multiple schools; must include caveat
- *(Metaphor)* — explicitly marked; never used as proof
- *(Speculative)* — hypothesis or conjecture; label clearly

**Minimum bar**
- Empirical/Derivation claims: either source, derivation sketch, or explicit "out of scope" caveat.
- Interpretation-dependent claims: must include a precision note.

**Sources / Further Reading (v4 requirement for physics/math/comp claims):**
Add 3–5 bullets at the end of the section. Prefer primary sources, textbooks, or survey papers.

### Step 2.6: Representation & Transfer Checks

High-level content often fails because the learner can't **move between representations**.

Add/verify at least two representations where appropriate:
- **Math/Physics**: words ↔ equation ↔ diagram ↔ limiting case ↔ units
- **Computation**: concept ↔ pseudocode ↔ runnable code ↔ test cases
- **Cog sci**: verbal model ↔ toy model ↔ experiment prediction
- **Philosophy**: claim ↔ definitions ↔ argument structure ↔ counterexample

**Transfer check** (pick one per lesson as graded requirement):
- "Translate this equation into words."
- "Write the equation that matches this diagram."
- "Given this code, state the invariant it preserves."
- "Give a counterexample to the claim; if none, explain why not."

### Step 3: Prerequisite Chain Check

Cross-reference terms against the prerequisite map:

```
Lesson 000:
  000.01: void, semiotics, signifier, signified, potentiality, vacuum expectation, Anomalon, virtual particle
  000.02: distinction, marked/unmarked, Laws of Form, simplex, triangle, Spencer-Brown, boundary, closure
  000.03: recursion, self-reference, fixed point, Euler's identity, feedback loop, strange loop, eigenvalue, consciousness
  000.04: Pachner move, simplicial complex, bistellar flip, tetrahedron, 3-simplex, discrete time, state evolution, homotopy
  000.05: topological knot, defect, Jones polynomial, knot invariant, linking number, unknot, trefoil, rest mass
  000.06: emergence, recursion, self-organization, complexity, computation, consciousness, ASI, fixed point
  000.07: Laws of Form, mark, cross, calling, crossing, re-entry, imaginary value, flip-flop
  000.08: semiotics, sign, object, interpretant, Peirce, icon, index, symbol
  000.09: simulacra, hyperreal, Baudrillard, simulation, precession, map, territory
  000.10: axiom, postulate, theorem, Euclid, point, line, surface, parallel
  000.11: symmetry, transformation, invariance, group, conservation, Noether
```

Any term used before its introduction section = PREREQUISITE_VIOLATION

**Allowed exception**
- A term may appear early only if explicitly marked *(preview)* and the later "full treatment" location is named.

### Step 3.5: Misconceptions & Checks for Understanding

List 2–5 likely misconceptions for the target audience. For each one, add a check.

**Template**
- Misconception M1: {what they might incorrectly believe}
  - Check: a 1–2 sentence question or micro-task
  - Fix: the minimal corrective explanation + anchor

If you can't name misconceptions, the content is probably too abstract or the target audience isn't well defined.

### Step 3.6: Misconception Inventory *(NEW in v4)*

In addition to per-exercise wrong-answer feedback, explicitly list **2–5 predictable misconceptions** for the target audience at the section level, each with:
- the misconception (naive model),
- the diagnostic question that detects it,
- the minimal corrective explanation.

**Template**
```markdown
## Misconception Inventory

| # | Misconception | Diagnostic Question | Corrective |
|---|---------------|---------------------|------------|
| M1 | {naive model} | {1-sentence probe} | {minimal fix} |
| M2 | ... | ... | ... |
```

### Step 4: Style Guide Compliance

Check against `course_style_guide.md`:
- [ ] Big idea present (one sentence)
- [ ] Learning objectives present (1–3, measurable)
- [ ] Diagnostic probe present
- [ ] Inline micro-checks present (v4)
- [ ] Lexicon has max 8 terms
- [ ] Physics anchor included
- [ ] Precision note included (esp. interpretation-dependent claims)
- [ ] Claim tags used for physics claims (v4)
- [ ] Sources footer for physics/math claims (v4)
- [ ] 4 exercises present
- [ ] Exercises include expected answer / rubric + at least one common wrong answer
- [ ] Alignment map present (using section headings)
- [ ] Summary (2-3 sentences)
- [ ] ASCII diagrams where helpful
- [ ] No hedging language ("perhaps", "sort of")

### Step 4.5: Accessibility & Cognitive Load

Quick pass to reduce unnecessary friction:

- **Chunking**: paragraphs <= ~5 lines; lists for dense sequences
- **Signposting**: "You'll learn / Next / Summary" markers present
- **Terminology density**: avoid stacking 3+ new terms in one sentence
- **Definitions at point of first use** (or marked as *(preview)*)
- **Formatting**: avoid relying on color alone; code blocks are runnable
- **Optional**: provide a "minimum path" (what to read if short on time)

If the audience includes beginners, prioritize shorter sentences and concrete examples.

### Step 4.6: Flow & Insight Pass

Treat teaching like control of prediction error:
- **Clear goal**: learner knows what "success" looks like (LO phrased as action).
- **Immediate feedback**: every 2–5 minutes, learner can check themselves.
- **Challenge/skill balance**: if exercises jump difficulty, insert a "bridge" exercise.
- **Aha triggers**: include at least one of:
  - **Limiting case** (parameter → 0/∞)
  - **Invariant** (what stays the same under transformation?)
  - **Symmetry** (what can't change?)
  - **Compression** (shorter description replaces longer one)
  - **Counterexample** (break a naive rule)

### Step 5: Generate Report

```markdown
# Pedagogy Review: {file_path}

## Status: PASS | NEEDS WORK | REJECT

## Learning Objectives & Alignment

### Objectives
- LO1: ...
- LO2: ...
- LO3: ...

### Alignment Map
| Learning Objective | Where taught (section) | Where checked | Pass criteria |
|---|---|---|---|
| LO1 | | | |
| LO2 | | | |
| LO3 | | | |

## Diagnostic Probe Results
- Probe used:
- Common wrong answer(s):
- Scaffolding added:
- Re-probe result:

## Inline Micro-Checks Summary *(NEW in v4)*
- Where checks occur (section headings):
- Check types used:
- Common misses + scaffolds added:

## Scores

| Dimension | Score | Weight | Weighted |
|-----------|-------|--------|----------|
| Clarity | X | 30% | X.XX |
| Accuracy | X | 25% | X.XX |
| Prerequisites | X | 20% | X.XX |
| Engagement | X | 15% | X.XX |
| Atomicity | X | 10% | X.XX |
| **Overall** | | | **X.XX** |

## Representation/Transfer Notes
- Representations present:
- Missing representation(s):
- Transfer check(s) added:

## Sources / Further Reading *(NEW in v4 when physics/math/comp touched)*
- 3–5 bullets (primary sources, textbooks, surveys).

## Issues Found

### [ISSUE-001] {Dimension}: {Section heading}
**Severity**: HIGH | MEDIUM | LOW
**Issue**: {description}
**Current**: "{quoted text}"
**Proposed**: "{improved text}"

## Exercise Audit

| Exercise | Objective(s) assessed | Difficulty (1–5) | Expected answer / rubric present? | Common wrong answer + feedback? |
|---|---|---:|---|---|
| Ex1 | | | | |
| Ex2 | | | | |
| Ex3 | | | | |
| Ex4 | | | | |

## Domain-Specific Audit

### Math/Physics
- [ ] One worked example (fully annotated)
- [ ] One faded example (some steps blank)
- [ ] One **Independent Attempt** (clearly labeled; solutions separated by divider/collapse)
- [ ] Claim tags used (Definition/Empirical/Derivation/etc.)
- [ ] Units/dimensions sanity check where relevant
- [ ] Boundary/limiting case check
- [ ] Sources footer present

### Philosophy
- [ ] Terms disambiguated (stipulative definitions allowed, but explicit)
- [ ] Argument map (premises → conclusion)
- [ ] At least one strong objection + response (or "open problem" note)
- [ ] Distinguish claim types: analytic / synthetic / normative / metaphysical

### Computation
- [ ] Runnable snippet or precise pseudocode
- [ ] At least 2 tests (normal + edge case)
- [ ] Complexity note if performance-relevant
- [ ] Common bug pattern + fix

### Cog Sci
- [ ] Mechanism vs description distinguished
- [ ] At least one testable prediction
- [ ] Alternative explanation noted if important

## Misconception Inventory *(NEW in v4)*

| # | Misconception | Diagnostic Question | Corrective |
|---|---------------|---------------------|------------|
| M1 | | | |
| M2 | | | |

## Prerequisite Violations

| Term | Used In | Should Introduce In |
|------|---------|---------------------|
| {term} | {Section} | Section {X} |

## Accessibility & Load Notes

- Chunking: OK / Needs work
- Terminology density: OK / Needs work
- Signposting: OK / Needs work
- Code/snippets runnable: OK / Needs work
- Suggested edits: ...

## Style Guide Compliance

- [x] Big idea present
- [ ] Lexicon has max 8 terms ← VIOLATION: 10 terms
- [x] Physics anchor included
- [ ] Inline micro-checks (v4) ← NEEDS: add 2 checks
- [ ] Claim tags (v4) ← NEEDS: tag physics claims
- [ ] Sources footer (v4) ← NEEDS: add 3-5 sources
...

## Recommendations

1. {Specific actionable recommendation}
2. {Specific actionable recommendation}
```

## Exercise Quality Mini-Rubric

Use this when "4 exercises present" is technically true but learning still doesn't stick.

Score each exercise 1–5:
- **Prompt clarity**: can the learner start without guessing what's asked?
- **Fit to objective**: does it actually test the LO (not trivia around it)?
- **Feedback**: expected answer or rubric + at least one "wrong but plausible" answer
- **Difficulty ramp**: Ex1 easier than Ex4; no sudden leaps
- **Time estimate**: roughly 2–5 min each, unless explicitly "deep dive"

Any exercise scoring <= 2 triggers an issue ticket.

## Improvement Patterns

### Worked Example → Faded → Independent

1) Full worked solution with reasoning.
2) Second example with 30–50% steps omitted.
3) Third: **Independent attempt** (clearly labeled) + answer check after divider.

### Inline Micro-Check Pattern *(NEW in v4)*

Insert after each major concept block (~3-5 paragraphs):

```markdown
---

**✓ Check:** {1-sentence question}

*(Answer: {brief answer})*

---
```

Or use callout format:
```markdown
> **Stop:** Translate the equation above into plain words before continuing.
```

### Invariant First Pattern

Start with "what stays the same" before details.
- Physics: conserved quantity / symmetry
- Math: invariant under operation
- Computation: loop invariant / type invariant
- Philosophy: criterion of identity / persistence condition

### Argument Map Pattern

**Claim:** …
**Premise 1:** …
**Premise 2:** …
**Therefore:** …
**Objection:** …
**Reply:** …

### Prediction-First Microcheck

Before explaining, ask for a prediction. Then explain *in terms of the learner's error*.

### Claim Tagging Pattern *(NEW in v4)*

Add inline tags to non-trivial claims:

```markdown
The Casimir effect demonstrates that vacuum has measurable structure. *(Empirical)*

This suggests void is not absence but latent potential. *(Interpretation-dependent)*

We define potentiality as the capacity to become determinate. *(Definition)*
```

### Sources Footer Pattern *(NEW in v4)*

At end of section, before Summary:

```markdown
---

## Sources / Further Reading

- Casimir, H. B. G. (1948). "On the attraction between two perfectly conducting plates." *KNAW Proceedings* 51: 793-795.
- Weinberg, S. (1995). *The Quantum Theory of Fields*, Vol. 1. Cambridge UP.
- Milonni, P. W. (1994). *The Quantum Vacuum*. Academic Press.

---
```

### Objective-First Pattern

**Before:** Section introduces concepts, then adds exercises that feel loosely related.
**After:** State LO → teach minimal needed concepts → check → tighten based on wrong answers.

### Check-for-Understanding Pattern

Add a micro-check right after a dense paragraph:
- "In one sentence, what changed when X happened?"
- "Circle which statement is correct: (A) … (B) … (C) …"

### Wrong-Answer Feedback Pattern

For each exercise, add one plausible wrong answer and the fix:
- Wrong: "I think it's X because …"
- Feedback: "That reasoning assumes …; here's the missing constraint …"

### Jargon Fix Pattern

**Before:**
> The eigenstate collapses upon measurement.

**After:**
> The quantum state with definite value (eigenstate) changes upon measurement.
> *(Precision note: "collapse" is interpretation-dependent.)*

### Prerequisite Fix Pattern

**Option A - Introduce first:**
Add definition before first use.

**Option B - Mark as preview:**
> **superposition** *(preview)*: linear combination of states. Full treatment in Section 000.11.

### Abstract → Anchor Pattern

**Before:**
> Time emerges from discrete operations.

**After:**
> Time emerges from discrete operations. Just as a clock's second hand jumps between positions rather than flowing smoothly, spacetime in causal set theory consists of discrete events linked by causal order.

## Domain Expert Escalation

When to invoke domain skills:

| Claim Type | Skill to Invoke |
|------------|-----------------|
| QM interpretation | theoretical-physics |
| Mathematical proof | mathematical-physics |
| Topology/category theory | abstract-mathematics |
| Computational claim | computation |
| Philosophical assertion | ontology-philosophy |

Format for escalation:
```markdown
Domain review needed: theoretical-physics

**Claim**: "The wave function collapses instantaneously."
**Location**: {Section heading}
**Concern**: Interpretation-dependent; may violate physics-safe rule
**Question**: Is this claim defensible without commitment to Copenhagen?
```

## Calibration Appendix

To reduce reviewer drift, keep 1–2 "gold standard" scored examples.

**Template**
- Example name: {e.g., Lesson 000.02 excerpt}
- Audience: ...
- Scores: ...
- Why those scores: 3–6 bullets citing specific sections
- Common disagreements: what reviewers tend to over/under-weight

## Improvement Log Template

After fixes are applied:

```markdown
# Improvement Log: {file_path}

**Reviewer**: pedagogy
**Date**: {date}
**Original Score**: X.XX
**Final Score**: X.XX

| Issue ID | Status | Change Made | Evidence |
|----------|--------|-------------|----------|
| ISSUE-001 | Fixed | Added eigenstate to lexicon | Lexicon section |
| ISSUE-002 | Fixed | Added (preview) marker | Void section |
| ISSUE-003 | Escalated | Sent to theoretical-physics | Awaiting |
```

# Thinker-to-Check Mapping Appendix

Use this appendix to translate "great thinkers" into **concrete review checks**. The goal is to keep reviews mechanical:
**If a thinker's insight matters, it should show up as a check, a probe, a representation requirement, or a feedback loop.**

## Quick Map (Thinker → Pedagogy Primitive → Skill Lever)

| Thinker / Lineage | Pedagogy primitive (what they explain) | Where it lives in this skill | What to add if missing |
|---|---|---|---|
| **Claude Shannon** | Channel capacity, noise, coding | Step 4.5 (Load), Step 0.5 (Probe) | Reduce "bandwidth": shorten sentences, chunk, add redundancy via multiple representations |
| **Miller / Baddeley** | Working memory limits, chunking | Step 4.5 (Load) | Chunk content; add intermediate "bridge" steps; avoid multi-operator leaps |
| **Broadbent / Treisman** | Attention filters; missed signals | Step 0.5 (Probe), Step 4.5 (Signposting), Step 0.6 (Micro-checks) | Insert micro-checks; add headings and "You'll learn…" markers |
| **Ausubel** | Prior knowledge is the main variable | Step 0.5 (Probe), Step 0 (LO alignment) | Add an "advance organizer": 3-sentence preface connecting to known schema |
| **Piaget** | Assimilation vs accommodation | Step 3.5 (Misconceptions), Step 4.6 (Insight) | Explicitly call out the "naive model" and show why it breaks |
| **Vygotsky** | ZPD, scaffolding, internalization | Step 0.5 (Probe → scaffold → re-probe) | Add scaffolds: definitions, worked example, simpler subproblem, then re-test |
| **Bruner** | Structure of a discipline; representation formats | Step 2.6 (Representation & Transfer) | Add words ↔ symbols ↔ diagrams ↔ examples; spiral back later |
| **Chi (ICAP)** | Activities that cause real learning | Step 4.6 (Feedback cadence) | Upgrade exercises from "active" to "constructive/interactive" (explain, generate, compare) |
| **Gestalt (Duncker/Köhler)** | Insight as re-representation | Step 4.6 (Aha triggers), Step 2.6 | Add a representation switch: diagram, limiting case, counterexample, symmetry |
| **Newell & Simon** | Problem spaces; operators and heuristics | Step 2.6 (Transfer), Improvement patterns | Add explicit "operators": moves, heuristics, invariants, search constraints |
| **Pólya** | Heuristics for unknown problems | Improvement patterns; Exercises | Add a "move list" + prompt: "What can you try next?" "What changes if…?" |
| **Lakatos** | Proofs evolve via refutation | Step 3.5 (Misconceptions), Step 4.6 (Counterexample) | Add a "refutation exercise": find counterexample → patch lemma → restate theorem |
| **Bjork(s)** | Retrieval, spacing, desirable difficulties | Exercises + audit; Step 4.6 | Add retrieval checks; spacing/interleaving; avoid massed re-reading |
| **Ericsson** | Deliberate practice + feedback | Exercise audit; Improvement patterns | Add "targeted loop": goal → attempt → feedback → repeat on weakest sub-skill |
| **Bloom** | Mastery learning gates | Step 0 alignment; Reporting | Add explicit pass criteria; "no advance until probe passes" |
| **Mayer** | Multimedia principles | Step 4.5 (Load), Representation | Remove seductive details; align words+diagrams; avoid redundant narration+text |
| **Csikszentmihalyi** | Flow: challenge/skill + fast feedback | Step 4.6 (Flow & Insight), Step 0.6 (Micro-checks) | Add bridge exercises, immediate checks, clear success criteria |
| **Grice / Clark** | Implicature + common ground | Step 1 (Audience), Step 4 (Style/Precision) | Add definitions, disambiguations, "precision notes," and assumption surfacing |
| **Pask** | Conversation as control system | Step 0.5 + re-probe; Step 0.6; Reporting | Add explicit "teach → check → adjust" loops; log wrong answers and fixes |
| **Wiener / Bateson / Maturana–Varela** | Feedback, control, structural coupling | Step 4.6 + Escalation | Treat teaching as regulation: measure error, adjust signal; don't "push harder," redesign coupling |

## Domain-Specific Translations

### Math / Physics
**Thinkers:** Shannon, Sweller, Bruner, Pólya, Lakatos, Gestalt, Newell–Simon, Bjork, Ericsson

**Non-negotiable checks**
- **Worked → Faded → Independent** (see patterns)
- **Representation switching**: words ↔ equation ↔ diagram ↔ limiting case ↔ units
- **Invariant / symmetry / conservation** called out where relevant
- **Prediction-first**: learner predicts before derivation
- **Error-correction loop**: wrong answer → diagnose → targeted reattempt
- **Claim tags + Sources footer** (v4)

**Micro-templates**
- *Prediction*: "Before we compute, what should increase/decrease if ___ changes? Why?"
- *Invariant*: "What quantity stays fixed under this transformation?"
- *Limiting case*: "What happens as x → 0 / ∞? Does it match intuition?"
- *Units*: "Check dimensions: LHS vs RHS."

### Philosophy
**Thinkers:** Grice, Clark, Pask, Kuhn, Duhem–Quine (holism), Lakatos (refutation dynamics)

**Non-negotiable checks**
- **Term disambiguation** at point of first use (stipulative allowed; label it)
- **Argument map**: premises → conclusion (and where definitions enter)
- **Counterexample / objection**: at least one strong objection + response or "open problem" note
- **Assumption surfacing**: list hidden premises learners might import

**Micro-templates**
- *Argument map*: "P1… P2… therefore C… (where does the key definition do work?)"
- *Objection*: "What's the best steelman objection? What premise would it attack?"
- *Common ground*: "If someone denies P1, what would convince them?"

### Computation
**Thinkers:** Norman (artifacts), Newell–Simon, Ericsson, Bjork, Mayer (media), Shannon (encoding)

**Non-negotiable checks**
- **Runnable artifact** or precise pseudocode
- **Tests**: normal + edge case (and an invariant if applicable)
- **Debug exercise**: "here's a failing case; locate the bug class and fix it"
- **Complexity note** when it affects feasibility

**Micro-templates**
- *Invariant*: "What property does this loop maintain each iteration?"
- *Edge case*: "What input breaks a naive implementation?"
- *Debug*: "Given failing test X, which assumption is false?"

### Cognitive Science
**Thinkers:** Piaget, Vygotsky, Chi, Baddeley, Broadbent/Treisman, Bateson

**Non-negotiable checks**
- **Mechanism vs description** explicitly distinguished
- **Testable prediction** included
- **Alternative explanation** noted when plausible
- **Diagnostic probe** to detect misconception early

**Micro-templates**
- *Prediction*: "If mechanism M is true, what should happen when we manipulate variable V?"
- *Alternative*: "What else could explain this data pattern?"

## Reviewer Cheatsheet (Minimal)

When you're short on time, do this:
1. Write 1–3 LOs.
2. Add a **Diagnostic Probe** (Step 0.5).
3. Add **1-2 inline micro-checks** per section (Step 0.6). *(v4)*
4. Ensure **2 representations + a transfer check** (Step 2.6).
5. Ensure **feedback every 2–5 minutes** via micro-checks (Step 4.6).
6. Add **claim tags** to physics claims + **sources footer**. *(v4)*
7. Fix **alignment map** to use section headings, not line numbers. *(v4)*
8. Ensure at least one **worked→faded→independent** loop (math/physics) OR **argument map + objection** (philosophy) OR **runnable + tests** (computation).

---

## Integration with Pedagogy Agent

This skill is invoked by the pedagogy agent as part of the review cycle:

1. `pedagogy` agent receives content for review
2. Agent invokes `pedagogy-improvement` skill for evaluation
3. Skill generates critique report
4. Agent coordinates domain expert reviews if needed
5. Author addresses flagged issues
6. Skill validates improvements
7. Agent approves final version

## Section Scaffolding Template

Quick reference for adding pedagogical structure to lesson sections. Every section MUST include these elements in order:

### 1. Learning Objectives (after Part: line)
```markdown
## Learning objectives

After this section, you will be able to:
1. **[Verb]** [what learner will do] (LO1)
2. **[Verb]** [what learner will do] (LO2)
```
Use verbs: Explain, Identify, Calculate, Distinguish, Apply, Describe, State, List

### 2. Diagnostic Probe (~1 min)
```markdown
## Diagnostic probe (1 min)

Before we begin: **[Multiple choice question testing prerequisite knowledge]**

(A) [Option]
(B) [Option]

*Think about your answer before continuing.*
```

### 3. Micro-Check (mid-content)
```markdown
> **✓ Check:** [Comprehension question]
>
> *(Answer: [Answer])*
```

### 4. Exercises (end, before Summary)
```markdown
## Exercises

### Exercise 1: [Title] (tests LO1)

**Problem:** [Problem statement]

**Expected answer:** [Correct answer]

**Common wrong answer:** "[Typical mistake]"
**Feedback:** [Explanation of why it's wrong and correct approach]
```

### 5. Alignment Map
```markdown
## Alignment map

| Learning Objective | Where taught | Where checked | Pass criteria |
|---|---|---|---|
| LO1: [Brief] | [Section heading] | Exercise 1, micro-check | [What demonstrates mastery] |
| LO2: [Brief] | [Section heading] | [where checked] | [What demonstrates mastery] |
```

### 6. Diagnostic Answer (after exercises)
```markdown
*Diagnostic answer: (X) — [Explanation why this is correct]*
```

---

## Claim Hygiene Quick Reference

Inline tags for epistemic labeling (append to claims):

| Tag Format | When to Use | Example |
|------------|-------------|---------|
| `*(Definition)*` | Agreed meaning | "We define closure as..." |
| `*(Empirical—[source, year])*` | Experimentally verified | "*(Empirical—Aharonov-Bohm effect, 1959)*" |
| `*(Derivation)*` | Follows from prior statements | Mathematical results |
| `*(Interpretation-dependent—[view])*` | Multiple schools disagree | "*(Interpretation-dependent—Copenhagen view)*" |
| `*(Speculative—[reason])*` | Hypothesis, not established | "*(Speculative—active research area)*" |
| `*(Metaphor)*` | Explicitly figurative | Analogies, not proof |

**Rule:** Physics-touching claims require at least one tag + Sources footer.

---

## Quick Commands

- **Full review**: Run complete 5-dimension evaluation + gates + domain audit
- **Prerequisite check only**: Just validate prerequisite chain
- **Style check only**: Just validate style guide compliance
- **Quick score**: Return scores without detailed issues
- **Exercise audit**: Return alignment map + exercise mini-rubric only
- **Misconception pass**: Return misconceptions + checks only
- **Domain audit**: Run domain-specific checklist only
- **v4 audit**: Check micro-checks, claim tags, sources, stable refs *(NEW)*
- **Cross-reference validation**: Generate structured report of all cross-references *(NEW)*

## Cross-Reference Validation Report

When validating cross-references across lessons, generate a structured report:

### Report Template

```markdown
# Cross-Reference Validation Report

**Date:** YYYY-MM-DD
**Scope:** [lesson(s) validated]
**Validator:** [agent type]

## Summary

| Metric | Count |
|--------|-------|
| Files checked | N |
| Internal links validated | N |
| External references validated | N |
| Issues found | N |

## Files Checked

| File | Sections | Links | Status |
|------|----------|-------|--------|
| lesson_000/000.01_void.md | 12 | 5 | OK |
| lesson_000/000.02_distinction.md | 15 | 8 | OK |
| ... | ... | ... | ... |

## Links Validated

### Internal Cross-References

| Source | Target | Status |
|--------|--------|--------|
| 000.03 → 000.01 (void) | 000.01_void.md | OK |
| 000.05 → 000.02 (distinction) | 000.02_distinction.md | OK |
| ... | ... | ... |

### External References

| Source | Reference | Verified |
|--------|-----------|----------|
| 000.01 | Casimir (1948) | Yes |
| 000.02 | Spencer-Brown (1969) | Yes |
| ... | ... | ... |

## Issues Found

| # | Severity | File | Issue | Recommendation |
|---|----------|------|-------|----------------|
| 1 | HIGH | 000.05 | Broken link to 000.99 | Remove or update reference |
| 2 | MEDIUM | 000.03 | Missing section anchor | Add anchor #eigenvalue |
| ... | ... | ... | ... | ... |

## Prerequisite Chain Validation

| Section | Prerequisites Used | All Defined? |
|---------|-------------------|--------------|
| 000.03 | void, distinction | Yes |
| 000.05 | recursion, eigenvalue | No (eigenvalue) |
| ... | ... | ... |

---

*Report generated YYYY-MM-DD*
```

### Usage Pattern

When invoking cross-reference validation via Explore agent:

```python
Task(
    description="Cross-reference validation",
    prompt="""Validate cross-references in [lesson path]:
    1. List all files checked
    2. Validate all internal section links
    3. Check prerequisite term usage
    4. Report any broken or missing references
    5. Output structured report in markdown table format
    6. Save report to sprint folder""",
    subagent_type="Explore"
)
```

**Source:** Sprint 073-0 STORY-073-0-003 (Cross-reference validation reporting)

## Related Skills

| Skill | Relationship |
|-------|--------------|
| education-engine | Content import and validation |
| content-factory | Content rendering pipeline |

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, EVIDENCE_BASED

Summary:
- Content evaluation decisions require user review (APPROVAL_REQUIRED)
- All scores and recommendations must cite specific evidence (EVIDENCE_BASED)
