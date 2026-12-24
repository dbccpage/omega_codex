--- yaml
title: ring_runner
file_name: ring_runner.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/ring_runner.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Ring Runner Convention (Turnkey Loop)

This runner is a lightweight operational contract. It's designed to be used manually or scripted later.

## Artifacts per Lesson
For each lesson `{lesson_id}` maintain:
- `{lesson_id}.md` - lesson content
- `{lesson_id}.REGRESSION.md` - must-pass probe suite (optional but recommended)
- `{lesson_id}.TICKETS.md` - current open ticket packet (optional)

## The 4-Step Turnkey Loop

### 1) BASELINE (Student Agent)
**Input:** `{lesson_id}.md`
**Output:** baseline probe set + 0-N tickets

**Baseline probe set (minimum 5):**
1. **Diagnostic probe** (1-2 min): discrimination/prediction/construct
2. **Transfer probe**: convert representation A->B
3. **Micro-check probe**: an inline check that should occur mid-lesson
4. **Independent attempt probe**: solve a short exercise; show plan + check
5. **Claim hygiene probe** (if physics/math/comp touched): label claim type + ask "what would falsify this?"

**Baseline record format**
```markdown
[BASELINE] {lesson_id}
Probe pass rate: {x}/{n}

Probes:
1) {prompt} - PASS/FAIL - notes
...
```

If any of the Student Hard Gates fail -> create tickets.

### 2) PATCH (Pedagogy Agent)
**Input:** ticket packet + lesson file
**Output:** patched lesson + patch notes

**Patch policy**
- Address all S0 tickets first.
- One change-set per ticket if possible.
- Add/extend `REGRESSION.md` with any new acceptance probes.

### 3) VERIFY (Student Agent)
**Input:** patched lesson + patch notes
**Output:** verification report

**Verification set**
- Rerun each ticket's **acceptance probe**
- Rerun baseline probes #1-#3 (diagnostic/transfer/micro-check) to detect collateral damage
- If any fail -> REOPEN ticket with updated observed behavior

**Verification report format**
```markdown
[VERIFY] {lesson_id}
Results:
- {ticket id}: VERIFIED | REOPEN | ESCALATE
Probe deltas:
- {probe}: was FAIL -> now PASS (or still FAIL)
New tickets:
- ...
```

### 4) FREEZE (Stop Condition)
Freeze the lesson (no more edits) when:
- baseline probes pass rate >= 80%
- no S0/S1 tickets remain (see [ticket_schema.md](ticket_schema.md) for severity definitions)
- regression suite contains at least:
  - 1 diagnostic probe
  - 1 transfer probe
  - 1 misconception probe
  - 1 claim-hygiene probe (if relevant)
  - 1 retrieval prompt

## Minimal Commands (Human Workflow)

- `RUN BASELINE {lesson_id}` -> produces ticket packet
- `APPLY PATCH {lesson_id}` -> produces patch notes
- `RUN VERIFY {lesson_id}` -> produces verification report
- `FREEZE {lesson_id}` -> locks lesson + records regression suite
