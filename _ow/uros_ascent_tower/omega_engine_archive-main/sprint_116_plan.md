# Sprint 116 Plan

**Sprint:** 116
**Title:** CI Feedback Loop & Skill Compression
**Type:** Tooling + Meta
**Capacity:** 22 points (6 stories)
**Branch:** sprint-113 (shared branch)

## Sprint Goal

Build reusable infrastructure for CI review parsing, skill compression, and commit quality gates. Standardize error handling across MCP handlers.

## Backlog Source

`.anomalon/sprints/116/ooutwire_backlog.md`

## Sprint Backlog

### STORY-116-001: CI Review Parser (5 pts)

**As a** developer,
**I want** a script that parses CI review output and GitHub PR comments,
**So that** automated feedback can be captured and tracked for learning.

**Acceptance Criteria:**
- [ ] `scripts/ci_review_parser.py` created with structured output
- [ ] Parses CI job failures, linter output, and review comments
- [ ] Tests: minimum 10 test cases
- [ ] Standalone CLI invocation supported

**Technical Notes:** Addresses O1 from ooutwire backlog. Creates foundation for automated review feedback loop.

---

### STORY-116-002: PR #122 Fixes (3 pts)

**As a** developer,
**I want** targeted fixes for the open PR #122 issues,
**So that** the PR can be merged cleanly.

**Acceptance Criteria:**
- [ ] `scripts/validate_eff_baseline.py` None guard fix applied
- [ ] `tests/test_eff_baseline.py` path type fix applied
- [ ] Verification tests created
- [ ] All existing regression tests pass

**Technical Notes:** Specific fixes for CI failures identified in PR #122.

---

### STORY-116-003: Skill Compression Analysis (3 pts)

**As a** process owner,
**I want** a tool that analyzes the skills directory for compression candidates,
**So that** we can reduce skill sprawl systematically.

**Acceptance Criteria:**
- [ ] `scripts/skill_compression_analysis.py` created
- [ ] Identifies oversized skills (LOC > 100)
- [ ] Classifies compression strategies (delete, consolidate, extract)
- [ ] Reports naming inconsistencies
- [ ] Tests covering analysis logic

**Technical Notes:** Addresses O2 from ooutwire backlog.

---

### STORY-116-004: Skill Compressor (5 pts)

**As a** process owner,
**I want** a tool that executes skill compression operations,
**So that** identified compression candidates can be processed.

**Acceptance Criteria:**
- [ ] `scripts/skill_compressor.py` created
- [ ] Supports delete, consolidate, and extract operations
- [ ] `.claude/skills/skill-compressor/SKILL.md` slash command created
- [ ] Tests for all compression strategies
- [ ] Dry-run mode supported

**Technical Notes:** Depends on Story 003 analysis output.

---

### STORY-116-005: Commit Workflow Gates (3 pts)

**As a** developer,
**I want** automated pre-commit quality gate enforcement,
**So that** commit quality is validated before code enters the repository.

**Acceptance Criteria:**
- [ ] `scripts/commit_gates.py` created
- [ ] Validates lint, format, and test status
- [ ] Integrates with github skill (Section 13)
- [ ] Tests for gate logic

**Technical Notes:** Complements Soviet Inspector for pre-commit enforcement.

---

### STORY-116-006: MCP Handler Error Standardization (3 pts)

**As a** developer,
**I want** consistent error_response patterns across all MCP handlers,
**So that** error handling is uniform and predictable.

**Acceptance Criteria:**
- [ ] `error_response` pattern migrated to crystallizer_handlers.py
- [ ] `error_response` pattern migrated to memory_handlers.py
- [ ] `error_response` pattern migrated to ontology_handlers.py
- [ ] Cleanup logging in cartographer_handlers.py
- [ ] All 28 regression tests pass
- [ ] Verification tests for error standardization

**Technical Notes:** 4 handler files modified. Must not break existing handler behavior.

---

## Execution Strategy

| Batch | Stories | Pattern | Dependencies |
|-------|---------|---------|--------------|
| Batch 1 | 001, 002, 003 | 3 parallel subagents | None |
| Batch 2 | 004, 005 | Sequential (004 depends on 003) | Batch 1 complete |
| Batch 3 | 006 | Single agent | None (can overlap Batch 2) |

## Quality Gates

See `quality_gates.md` for full gate definitions.

## Tech Debt from Prior Sprints

| Item | Source | Status |
|------|--------|--------|
| BLOB end-to-end runtime verification | Sprint 113-0 AI-001 | Deferred (P1) |
| evaluation_handlers.py sys.path.insert | Sprint 113-0 AI-002 | Deferred (P3) |
| Minimum N tests in plan templates | Sprint 114 AI-003 | Addressed in this sprint |
