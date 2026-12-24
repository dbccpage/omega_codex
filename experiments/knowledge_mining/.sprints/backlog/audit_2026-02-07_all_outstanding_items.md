# Outstanding Items Audit: 2026-02-07

**Source:** Blackrod sprint completeness audit across all sprints in `.anomalon/sprints/`
**Auditor:** Blackrod
**Branch at time of audit:** `feature/organism-activation`

---

## 1. INCOMPLETE SPRINTS

### Sprint 121 -- Executed, Never Formally Closed

- **Plan:** Yes (24 pts, 4 stories)
- **Kickoff:** Missing
- **Review:** Missing
- **Retrospective:** Missing (written as part of this audit)
- **Delivery:** Partial -- see Sprint 121 retro for details
- **Cleanup sprint 121-0:** Complete with retro (5 stories, 13 pts, 39 tests)

### Sprint 122-0 -- Planned, Never Executed

5 stories from Sprint 122 retrospective action items:

| Story | Points | Description |
|-------|--------|-------------|
| STORY-122-0-001 | 2 | Subagent Post-Merge Lint/Format |
| STORY-122-0-002 | 2 | Branch Discipline Enforcement |
| STORY-122-0-003 | 2 | Python 3.14 Numpy Compatibility |
| STORY-122-0-004 | 2 | CLI Dry-Run Integration Test |
| STORY-122-0-005 | 2 | Formal Sprint Docs Enforcement |

**Disposition needed:** Execute, merge into next sprint, or formally cancel.

### Sprint 114-0 -- Planned, Never Executed, Archived as Phantom

4 stories from Sprint 114 retrospective action items:

| Story | Points | Description |
|-------|--------|-------------|
| STORY-114-0-001 | 3 | Merge sprint-113 branch to main |
| STORY-114-0-002 | 2 | Document phantom sprint anti-pattern |
| STORY-114-0-003 | 2 | Update plan templates for minimum test counts |
| STORY-114-0-004 | 3 | Verify PipelineAgentInvoker wiring |

**Disposition needed:** Verify which items were addressed by later sprints, cancel remainder.

---

## 2. FAILING TESTS

Sprint 121 engine code has 12 failing tests out of 84:

### tests/test_task_router.py (2 failures)

| Test | Error |
|------|-------|
| `test_heuristic_moderate_task_tier_2` | `assert 1 == 2` -- tier classification wrong |
| `test_heuristic_complex_task_tier_3` | `assert 2 == 3` -- tier classification wrong |

**Root cause:** Heuristic scoring thresholds in `task_router.py` don't match test expectations.

### tests/test_cognition_defender.py (10 failures)

| Test | Error |
|------|-------|
| 6x `TestClassifyThreat.*` | `BreakReport.__init__() missing 3 required positional arguments` |
| 3x `TestCognitionDefender.*` | `ValueError: operands could not be broadcast together with shapes (3,) (384,)` |
| 1x `TestProcess.test_process_success` | Same shape mismatch |

**Root cause:** `BreakReport` dataclass gained 3 new fields (`evidence`, `prior_coherence`, `new_coherence`) after tests were written. Tests create `BreakReport` without these fields. Shape mismatch is from `MockHilbertMapper` returning 384-dim vectors vs test fixtures using 3-dim arrays.

### tests/test_local_inference.py -- ALL PASSING
### tests/test_diamond_press_content.py -- ALL PASSING

---

## 3. UNCOMMITTED CODE

Files in working tree, not committed to any branch:

| File | Lines | Sprint |
|------|-------|--------|
| `backend/engines/task_router.py` | 319 | 121-001 |
| `backend/engines/local_inference.py` | 249 | 121-002 |
| `backend/engines/diamond_press_content.py` | 212 | 121-004 |
| `tests/test_cognition_defender.py` | 242 | 121-003 (on main via 122 merge, modified locally) |

**Note:** `cognition_defender.py` (342 lines) IS committed on main via Sprint 122 merge. The test file exists on main but has local modifications.

---

## 4. DEFERRED WORK -- NEVER RE-SCHEDULED

### From Sprint 121 Plan (ADR-121-001)

| Item | Original Target | Status |
|------|----------------|--------|
| L10-008: Blackrod EFF Enforcement (3 pts) | 122+ | Never scheduled |
| L9-003: UOW Decomposition (5 pts) | 122+ | Never scheduled |
| L9-004: Parallel Workflow States (5 pts) | 122+ | Never scheduled |

### From Sprint 107-110 Roadmap (Ratified)

| Item | Original Target | Status |
|------|----------------|--------|
| Graphiti/Neo4j integration | 111+ | Deferred 4+ times, never done |
| Crystallizer Agent | 111+ | Deferred 3+ times, never done |
| EFF Automation | 112+ | Never scheduled |
| Event Spine Topology | 112+ | Never scheduled |
| Lesson 004 Full production | 111+ | Never scheduled |

### From Sprint 120 Retrospective

| Item | Original Target | Status |
|------|----------------|--------|
| Bandit SQL injection warnings (multi_engine_agent.py) | 121+ | Never addressed |
| BLOB Rename Phase 2 (703+ refs) | -- | Deferred 3+ times, never done |

### From Sprint 123 Backlog

| Item | Status |
|------|--------|
| Pipeline Agent Invoker (O1 wire-up) | Design exists, not implemented |

---

## 5. IGNORED RETROSPECTIVE ACTION ITEMS

| Action Item | Source | Target | Done? |
|-------------|--------|--------|-------|
| Ensure BLOB tools available | 120-0 retro AI-001 | Before 121 | NO -- 5+ sprints with zero BLOB submissions |
| Branch discipline enforcement | 122 retro #2 | 122-0 | NO -- 122-0 never executed |
| Formal sprint docs enforcement | 122 retro #5 | 122-0 | NO -- 122-0 never executed |
| Subagent post-merge lint step | 122 retro #1 | 122-0 | NO -- 122-0 never executed |
| Python 3.14 numpy compatibility | 122 retro #3 | 123 | NO |
| CLI dry-run E2E test | 122 retro #4 | 122-0 | NO -- 122-0 never executed |
| MCP pytest collection issue | logos-007-0 retro #1 | Backlog | Still in backlog |
| logos\ subproject decision | logos-007-0 retro #2 | ooutwire | Pending owner decision |

---

## 6. TECHNICAL DEBT REGISTER

| Item | Priority | Source | Notes |
|------|----------|--------|-------|
| Zero BLOB/Commitment submissions | HIGH | 120-0 retro | Calibration system is dead. 5+ sprints with zero data. |
| 12 failing tests (task_router + cognition_defender) | HIGH | Sprint 121 | BreakReport API mismatch + tier threshold mismatch |
| 3 uncommitted engine files | HIGH | Sprint 121 | task_router.py, local_inference.py, diamond_press_content.py |
| Bandit SQL injection warnings | MEDIUM | 120 retro | multi_engine_agent.py medium-severity findings |
| Python 3.14 numpy unavailability | MEDIUM | 122 retro | Test collection fails on 3.14 |
| Graphiti/Neo4j perpetually deferred | LOW | 107-110 roadmap | Either cancel or schedule |
| Crystallizer Agent perpetually deferred | LOW | 107-110 roadmap | Either cancel or schedule |
| BLOB Rename Phase 2 (703+ refs) | LOW | Multiple retros | Major refactor, repeatedly deferred |

---

## 7. DIRECTORY CLEANUP NEEDED

| Item | Action |
|------|--------|
| Sprints 113-122 in active dir | Archive to `000_sprint_archive/` |
| Sprint 200 directory | Misplaced Sprint 120 overflow -- clean up or document |
| Sprint 124 empty directory | Remove or plan |
| Sprint 125 empty directory | Remove or plan |
| `cr_async_patterns_review.md` in archive root | Move to appropriate location |

---

## 8. CHRONIC PATTERNS

1. **Cleanup sprints planned but not executed** -- 114-0 and 122-0 both exist as plans only. Retro action items systematically ignored.
2. **Branch discipline violations** -- Current branch is `feature/organism-activation` not a sprint branch. Sprint 122 accumulated on sprint-120 branch. Sprint 120 committed on sprint-119 branch.
3. **PPT ceremony bypass** -- Sprints 119, 120 ran informally. Restored for 120-0 but pattern recurred.
4. **BLOB deficit** -- Zero calibration data since Sprint 118+. MCP tools may not be functional.
5. **Perpetual deferral** -- Graphiti, Crystallizer, BLOB Rename have been deferred for 10+ sprints with no formal cancellation.
