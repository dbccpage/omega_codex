# Sprint 140-0: Cleanup Sprint

**Source:** Sprint 140 Retrospective Action Items
**Sprint Goal:** Address process gaps and enforcement improvements identified during Sprint 140 retrospective
**Capacity:** 8 points (Low — cleanup)
**Status:** PLANNED

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-140-0-001: Add "assert all state mutations" to Soviet Inspector rules | 2 | P1 | QA Architect | Retro Action #3 |
| STORY-140-0-002: Add ast.AnnAssign test case to standard latch test template | 1 | P2 | QA Architect | Retro Action #4 |
| STORY-140-0-003: Create "verification sprint" template with pre-baked artifacts | 3 | P1 | Scrum Master | Retro Action #6 |
| STORY-140-0-004: Eliminate sprint-folder code duplication | 2 | P2 | Developer Architect | Retro Action #8 |

**Total:** 8 points

---

## Stories

### [STORY-140-0-001] Soviet Inspector: Assert All State Mutations

**As a** QA architect
**I want** the Soviet Inspector to check that all observable state changes in a test are asserted
**So that** tests cannot silently pass without verifying side effects (fuel, errors, trace)

**Acceptance Criteria:**
- [ ] Inspector rule: if a method under test mutates `.fuel`, `.errors`, `.trace`, or `.context`, the test must assert those fields
- [ ] Rule documented in inspector README
- [ ] Retroactively verify Sprint 140 tests still pass the new rule

**Estimate:** 2 points

---

### [STORY-140-0-002] Latch Test Template: ast.AnnAssign Coverage

**As a** QA architect
**I want** the standard sentinel latch test template to include annotated assignment test cases
**So that** future latch implementations don't miss `ast.AnnAssign` patterns

**Acceptance Criteria:**
- [ ] Test template includes `state: list = []` (should fail), `MAX_N: int = 100` (should pass), `x: int` (stub, should pass)
- [ ] Template documented in testing conventions

**Estimate:** 1 point

---

### [STORY-140-0-003] Verification Sprint Template

**As a** Scrum Master
**I want** a "verification sprint" template that front-loads planning artifact creation
**So that** sprints where implementation precedes planning still satisfy the PPT workflow gates

**Acceptance Criteria:**
- [ ] Template file `.anomalon/templates/verification_sprint/` with `kickoff.md`, `quality_gates.md`, `sprint_plan.md`, `completion.md` stubs
- [ ] Template documented in sprint-planning skill
- [ ] Pre-gate check in sprint-retrospective skill recognizes verification sprint pattern

**Estimate:** 3 points

---

### [STORY-140-0-004] Eliminate Sprint-Folder Code Duplication

**As a** developer
**I want** a single source of truth for invariant kernel code
**So that** `.anomalon/sprints/140/src/` and `anomalon_kernel/invariant/` don't diverge

**Acceptance Criteria:**
- [ ] Decision documented: either (a) remove code from sprint folder, (b) symlink, or (c) add CI check for drift
- [ ] Chosen approach implemented for Sprint 140
- [ ] Convention documented for future sprints

**Estimate:** 2 points

---

## Definition of Done

- [ ] All 4 stories complete
- [ ] All tests pass
- [ ] Documentation updated
- [ ] Committed to `sprint-140-0` branch
