---
name: student-learning
description: Student-side methodology for learning deeply across math, physics, philosophy, cognitive science, and computation. Use to study lessons, self-assess understanding, maintain flow, and generate high-signal tickets for the Student↔Pedagogy ring.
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

# Student Learning Skill (v2.1)

This skill turns a lesson into **model change**: signal -> relevance -> prediction error -> updated representation -> stabilized skill.

It is designed to operate both:
- **In unison** with the pedagogy agent (requesting scaffolds, reporting confusion precisely), and
- **In opposition** (stress-testing clarity, catching hidden assumptions, and generating counterexamples).

---

## Student Definition of Done (Hard Gates)

Mark the lesson **INCOMPLETE** if any of these are missing:

1. **LO Restatement**: You can restate each learning objective in your own words.
2. **Diagnostic Confidence**: You can pass a 60-120s probe without hints (or can name the missing prerequisite precisely).
3. **Two-Representation Transfer**: You can convert between at least two representations (e.g., words <-> equation, claim <-> argument map, concept <-> pseudocode/tests).
4. **Independent Attempt**: You completed at least one attempt before seeing the solution (see timer rule).
5. **Error Log Entry**: At least one mistake is recorded (even if tiny): what you believed, what failed, what changed.
6. **Retrieval Check**: After a delay (>=10 minutes), you can recall the big idea + key steps without looking.
7. **Regression Pass (Ring Gate)**: You can pass the must-pass probes in `{lesson_id}.REGRESSION.md` (or the default 5 baseline probes if regression does not exist yet).
8. **Calibration Gate**: Any "wrong at >=80% confidence" is captured as a misconception and triggers scaffold + re-probe before moving on.
9. **Interleaving Gate**: You ran at least one probe from a prior **frozen** lesson's regression suite during this session.

> Note: delayed retrieval is for human learners. Automated ring validation may only test immediate recall; still record "no delay" vs "delayed" explicitly.

---

## Study Loop: The 6-Step Control System

### Step 0: Set the Channel
- Environment: remove distractions; set timer 10-15 min.
- Goal: choose **one** learning objective to target this sprint.

### Step 1: Pre-Flight Probe (Relevance Test)
Pick one probe (1-2 minutes):
- **Predict**: "If X changes, what should happen to Y? Why?"
- **Discriminate**: choose which statement is true (two plausible distractors).
- **Construct**: "Give the simplest example/counterexample for ___."
- **Explain**: "Define ___ in one sentence."

**Protocol:**
- Record **Answer + Confidence (0–100%)**.
- If you fail: write the missing prerequisite as a noun phrase (e.g., "loop invariant," "compactness," "Born rule"), then request one scaffold.
- If you are **wrong at >=80% confidence**: create a Misconception Capture Card immediately.

### Step 2: Comprehension Pass (Decode Signal)
Read/watch the segment once. Do **not** highlight.
Instead, write a **3-line compression**:
1) Big idea (one sentence)
2) Key mechanism / argument (2-3 bullets)
3) One anchor (physical / computational / philosophical)

### Step 3: Representation Switch (Make it Move)
Do one conversion:
- Words -> equation or diagram
- Equation -> words
- Diagram -> invariant or limiting case
- Claim -> argument map (P1, P2, ... therefore C)
- Concept -> pseudocode + 2 tests (normal + edge case)

**Rotation rule:**
- Do not repeat the same conversion type two sprints in a row.
- Across 3 lessons, cover at least 3 distinct conversion types.

### Step 4: Independent Attempt (Error-Correcting Code)
Attempt an exercise **before** viewing solutions.

**Timer rule:**
- Spend **3–7 minutes** attempting before peeking at hints/solutions.
- If you peek early, label it **Assisted Attempt** and complete one additional **Independent Attempt** afterward.

For each attempt, record:
- **Plan**: the move you intend (Polya-style)
- **Execution**: steps
- **Check**: units/invariants/edge cases/objections (choose one)
- **Result**: pass/fail

### Step 5: Error Log + Fix
For each failure (or near-miss):
- **Naive model**: what you assumed
- **Breakpoint**: where it failed
- **Patch**: new rule/definition/invariant
- **Tiny test (required)**: a minimal probe that would fail under the naive model and pass under the patch
- **Re-test**: run the tiny test immediately

**Calibration rule:**
- If failure was high-confidence, add:
  - Why you were confident
  - What cue would have warned you earlier

### Step 6: Retrieval + Spacing
- After 10-20 minutes: write from memory:
  - big idea
  - 3 key steps/claims
  - one example
- Schedule a revisit using **probe-first** spacing (see Appendix: Adaptive Retrieval Scheduling).

**Probe-first rule:**
- A scheduled review only "counts" if it begins with a **probe** (free recall / cued recall / application), not rereading.

**Interleaving rule:**
- After each sprint, run **one probe** from the previous frozen lesson's regression suite.
- At least once every 3 sessions, the interleaved probe must be a **transfer** probe (not recognition).

---

## Student Rubric (Quick Self-Score)

Score 1-5 each:
- **Clarity-in-head**: can you explain without notes?
- **Transfer**: can you apply to a new example?
- **Stability**: can you recall later?
- **Precision**: can you label claim types (def/empirical/derivation/metaphor/speculative)?
- **Flow**: were you engaged without confusion spirals?

If any score <=2, request a scaffold or rewrite segment.

---

## Templates

### A) One-Minute Status Message (to Pedagogy Agent)
Use this to get fast help without rambling.

```markdown
Lesson: {id}
Objective: {LO#}

I can: {one thing I can do}
I can't: {precise failure}
Where I got stuck: {heading/step}
My current model: {one sentence}
What I tried: {2 bullets}
My best guess: {one sentence}
Request: {one scaffold type}
```

Scaffold types: definition, worked example, faded example, bridge exercise, counterexample, analogy warning, representation switch, prerequisite map.

### B) Misconception Capture Card
```markdown
Misconception:
Trigger question:
Wrong-but-plausible answer:
Why it's wrong:
Correct rule:
Tiny test:
Confidence (0–100%):
Early warning cue:
```

### C) Retrieval Prompt Generator
```markdown
Prompt:
Expected outline:
Common failure:
Hint (1 line):
```

---

## Adversarial Mode (Opposition to Improve the Platform)

Use these to stress-test lessons:
- **Find the hidden premise** (what must be true for the argument to work?)
- **Construct the smallest counterexample**
- **Change a parameter and predict the limit (0/infinity)**
- **Swap representation** (if it fails, clarity is fragile)
- **Debug the pseudocode** (introduce a bug; locate it)
- **Ask: what would falsify this?** (empirical claim test)

### Ticket Output (v2.1: test-required)

No complaint without a test. Every ticket must contain:
- failing probe (prompt/expected/observed)
- minimal fix
- acceptance probe + pass criteria

Severity is defined in `ticket_schema.md`:
- **S0** blocks progress
- **S1** high impact / misconception risk
- **S2** medium impact
- **S3** polish

```markdown
[STUDENT-TEST] {lesson} #{n}
Type: PREREQ|CLARITY|TRANSFER|CLAIM_HYGIENE|EXERCISE|FLOW|DOMAIN
Severity: S0–S3
Anchor: {heading}

Failing probe:
- Prompt:
- Expected:
- Observed:
- Confidence: {0–100%}

Minimal fix:
- Change:
- Location:

Acceptance probe:
- Prompt:
- Pass criteria:
```

---

## Student Regression Runner (Turnkey Ring Loop)

Use this when a lesson is under active patching.

1) Load `{lesson_id}.REGRESSION.md` (if present).
2) Run the **baseline 5** probes (diagnostic, transfer, micro-check, independent attempt, claim hygiene).
3) For each failure: emit a STUDENT-TEST ticket.
4) After pedagogy patches: rerun each ticket's **acceptance probe** + baseline probes #1–#3.
5) If pass rate >= 80% and no S0/S1 failures remain -> mark **VERIFIED**; stop generating new tickets unless regressions fail.

---

## Ring Protocol Integration

This skill participates in the Student <-> Pedagogy ring:

- **Baseline probes**: Run 5 minimum probes (diagnostic, transfer, micro-check, independent, claim hygiene)
- **Ticket generation**: Create STUDENT-TEST tickets for failures (test-required)
- **Verification**: Rerun acceptance probes after pedagogy patches
- **Regression**: Add verified probes to REGRESSION.md
- **Stop condition**: VERIFIED when baseline pass rate >=80% and no S0/S1 tickets remain

See: [ring_protocol.md](../_shared/ring_protocol.md) | [ticket_schema.md](../_shared/ticket_schema.md) | [ring_runner.md](../_shared/ring_runner.md)

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| pedagogy-improvement | Ring partner: receives STUDENT-TEST tickets, provides patches |
| systematic-debugging | Shares error analysis patterns (naive model → breakpoint → patch) |
| autoskill | Model for capturing corrections into durable knowledge |

**Family:** education (see [family_registry.md](../_shared/family_registry.md))

**Cross-family patterns:**
- Error logging format shared with `systematic-debugging`
- Evidence-based claims shared with `code-review`
- Iterative refinement shared with `autoskill`

---

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED

---

# Appendix: Adaptive Retrieval Scheduling (Optional Advanced)

Default (if you don't want algorithms): **10 minutes**, **end-of-day**, **+2 days**, **+7 days** — probe-first each time.
Use adaptive scheduling only when you're managing a larger item pool or long-term retention goals.

## SM-2 Algorithm (Simplified)

For each item, track:
- **EF** (Easiness Factor): starts at 2.5, min 1.3
- **Interval**: days until next review
- **Repetition**: count of successful recalls

After each recall attempt, grade 0-5:
- 0-2: Failed recall → reset interval to 1 day (relearning)
- 3: Correct with difficulty → pass, but EF will drop (conservative spacing)
- 4: Correct → interval grows by EF
- 5: Perfect recall → interval grows by EF and a small bonus

```
IF grade < 3:
    interval = 1
    repetition = 0
ELSE:
    IF repetition == 0: interval = 1
    ELIF repetition == 1: interval = 6
    ELSE: interval = interval × EF

    EF = EF + (0.1 - (5 - grade) × (0.08 + (5 - grade) × 0.02))
    EF = max(1.3, EF)
    repetition += 1
```

## FSRS (Free Spaced Repetition Scheduler) - Modern Alternative

FSRS uses four parameters per item:
- **Stability**: how long memory lasts (days)
- **Difficulty**: inherent item difficulty (0-1)
- **Retrievability**: probability of successful recall (0-1)
- **State**: new/learning/review/relearning

Key insight: Schedule review when retrievability drops to ~90% (not fixed intervals).

## Practical Application

| Context | Recommended Approach |
|---------|---------------------|
| Single session | Fixed: 10min, end-of-session |
| Multi-day study | SM-2 with grades |
| Large item pool | FSRS with target 90% retrievability |
| Time-constrained | Priority queue by lowest retrievability |

## Retrieval Prompt Types

Vary prompt types to strengthen different memory pathways:

| Type | Example | Tests |
|------|---------|-------|
| **Free recall** | "What were the 3 key points?" | Organization, completeness |
| **Cued recall** | "Given X, what is Y?" | Association strength |
| **Recognition** | "Which of these is correct?" | Discrimination ability |
| **Application** | "Use concept to solve new problem" | Transfer strength |

Rotate types across review sessions. If free recall fails, don't immediately show answer—try cued recall first.
