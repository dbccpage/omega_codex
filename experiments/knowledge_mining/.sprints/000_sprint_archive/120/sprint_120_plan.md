# Sprint 120 Plan: "The Quantum Detector & Proof of Life"

**Date:** 2026-02-06
**Type:** Engine Infrastructure + Content Production
**Points:** 43
**Stories:** 9
**Capacity Override:** Requires ooutwire approval (>30 pts) -- user explicitly requested "large sprint"

---

## Sprint Goal

> Build the Symmetry Breaking Engine (SBE) that maps agent thoughts to Hilbert Space for hallucination/truth detection, AND produce Lesson 003 ("Quantum Bridge") as the first complete content deliverable through the Monkey->Jester->Pedagogy pipeline with Cartographer verification.

**Dual themes:**
1. **"The Quantum Detector"** -- SBE engine infrastructure (from Sprint 120 Architecture docs)
2. **"Proof of Life"** -- First end-to-end content production (from ratified Sprint 200 roadmap)

**Backlog Sources:**
- `.anomalon/sprints/120/Sprint 120_ Architecture of the Symmetry Breaking Engine.md`
- `.anomalon/sprints/200/sprint_120_plan.md` (ratified roadmap, APPROVED)
- `.anomalon/sprints/120/LAYER11/layer11.md` (Sovereign & Swarm architecture)

---

## Architecture Decision Records

**ADR-120-001: SBE subclasses Engine (ADR-034-001 compliance)**

SymmetryBreakingEngine follows the same Engine base class pattern as DiamondPressEngine (Sprint 119), WarEngine, ClaimsEngine, etc. It implements `process(EngineInput) -> EngineOutput` and uses CognitiveState as its primary data structure.

**ADR-120-002: sentence-transformers as optional dependency**

sentence-transformers (all-MiniLM-L6-v2) is required for Hilbert Space mapping but is heavy (~400MB with torch). Add as optional dependency group `[sbe]` in pyproject.toml. Tests use pre-computed fixtures when model unavailable. This is the Tier 1 embedding model implementation.

**ADR-120-003: Symmetry schema in sdlc database**

New `symmetry` schema in the sdlc database (alembic_sdlc.ini) for `minds`, `symmetry_breaks`, and `phase_transitions` tables. Follows existing pattern of dedicated schemas per domain.

**ADR-120-004: Content production is manual pipeline orchestration**

Lesson 003 production uses manual Monkey->Jester->Pedagogy orchestration (not automated DiamondPress). DiamondPress (Sprint 119) is designed for code hardening, not content. Future sprints may adapt the pipeline for content.

---

## Sprint 119 Status (Informal -- No PPT Docs)

Sprint 119 (Diamond Press) was fully delivered but without formal PPT documents:
- DiamondPressEngine: `backend/engines/diamond_press.py` (288 lines)
- HardenedLambdaCommitter: `backend/engines/lambda_commit.py`
- DiamondAuditor: `backend/engines/diamond_audit.py`
- Cartographer schemas: `backend/engines/schemas/cartographer_schemas.py`
- Symmetry Hunter schemas: `backend/engines/schemas/symmetry_hunter_schemas.py`
- **71 tests passing** across 4 test files

Sprint 119's code is committed and tested. Sprint 120 builds on this foundation.

---

## Stories

### Track A: Symmetry Breaking Engine (SBE) -- 23 points

---

### [STORY-120-001] SBE Skeleton (5 pts, P0)

**As a** system architect
**I want** a SymmetryBreakingEngine class with CognitiveState data structure
**So that** the system has infrastructure to detect hallucinations and symmetry breaks

**New files:**
- `backend/engines/sbe.py` -- SymmetryBreakingEngine, CognitiveState, SBEConfig
- `tests/test_sbe.py` -- 12+ tests

**Modified files:**
- `backend/engines/__init__.py` -- Add SymmetryBreakingEngine export

**Acceptance Criteria:**
- [ ] `CognitiveState` dataclass: hilbert_point (np.ndarray), coherence (float), entropy (float), symmetry_group (str), agent_id (str), timestamp
- [ ] `SBEConfig` (frozen): model_name, distance_threshold, coherence_threshold, entropy_threshold
- [ ] `SymmetryBreakingEngine(Engine)` following ADR-034-001
- [ ] `process(EngineInput) -> EngineOutput` orchestrates: embed -> measure -> detect -> report
- [ ] Engine registered in `backend/engines/__init__.py`
- [ ] Events emitted via InMemoryEventStore
- [ ] Works with mock embedder when sentence-transformers unavailable

**Test Requirements:**
- [ ] Test file: `tests/test_sbe.py`
- [ ] Minimum 12 tests
- [ ] **Assertion quality criteria:**
  - [ ] CognitiveState fields validated individually
  - [ ] Engine registration verified via import
  - [ ] process() returns valid EngineOutput
  - [ ] Mock embedder used (no real model in CI)
  - [ ] No `assert True` or `>= 1` patterns

**Estimate:** 5 pts, High complexity

---

### [STORY-120-002] Symmetry Schema (3 pts, P1)

**As a** database architect
**I want** tables to store cognitive states and detected symmetry breaks
**So that** SBE results are persisted for analysis and calibration

**New files:**
- `alembic_sdlc/versions/120_001_symmetry_schema.py` -- Migration

**Tables (in `symmetry` schema):**
- `symmetry.minds` -- agent_id, hilbert_point (JSONB), coherence, entropy, symmetry_group, created_at
- `symmetry.symmetry_breaks` -- mind_id (FK), distance, threshold, break_type, evidence, detected_at
- `symmetry.phase_transitions` -- mind_id (FK), old_group, new_group, trigger, transitioned_at

**Acceptance Criteria:**
- [ ] Alembic migration creates 3 tables in `symmetry` schema
- [ ] `upgrade()` creates schema + tables
- [ ] `downgrade()` drops tables + schema
- [ ] All columns typed with proper constraints (NOT NULL where required)
- [ ] Foreign keys with CASCADE delete
- [ ] Indexes on agent_id, detected_at, transitioned_at

**Test Requirements:**
- [ ] Test file: `tests/test_symmetry_schema.py`
- [ ] Minimum 6 tests
- [ ] **Assertion quality criteria:**
  - [ ] upgrade/downgrade round-trip tested
  - [ ] Table existence verified after upgrade
  - [ ] Column types and constraints verified
  - [ ] No tautological assertions

**Estimate:** 3 pts, Medium complexity

---

### [STORY-120-003] Hilbert Space Mapping (5 pts, P0)

**As a** ML engineer
**I want** text-to-Hilbert-space embedding with coherence and entropy metrics
**So that** agent thoughts can be mapped to mathematical state vectors for analysis

**New files:**
- `backend/engines/sbe_embedder.py` -- HilbertMapper, text_to_hilbert(), compute_coherence(), compute_entropy()
- `tests/test_sbe_embedder.py` -- 10+ tests

**Modified files:**
- `pyproject.toml` -- Add `[sbe]` optional dependency group with sentence-transformers

**Acceptance Criteria:**
- [ ] `text_to_hilbert(text: str) -> np.ndarray` converts text to state vector
- [ ] `compute_coherence(state_vector: np.ndarray) -> float` using inner product norm
- [ ] `compute_entropy(state_vector: np.ndarray) -> float` using Shannon entropy on probability amplitudes
- [ ] `HilbertMapper` class wraps model loading with lazy init
- [ ] `MockHilbertMapper` for testing without sentence-transformers
- [ ] Model: `all-MiniLM-L6-v2` (384-dim embeddings)
- [ ] Vectors normalized to unit sphere (Hilbert space requirement)

**Test Requirements:**
- [ ] Test file: `tests/test_sbe_embedder.py`
- [ ] Minimum 10 tests
- [ ] **Assertion quality criteria:**
  - [ ] Output dimensionality verified (384)
  - [ ] Unit norm verified (||v|| == 1.0 within tolerance)
  - [ ] Coherence in [0, 1] range
  - [ ] Entropy >= 0
  - [ ] Different texts produce different vectors
  - [ ] Mock mapper returns deterministic fixtures

**Estimate:** 5 pts, High complexity

---

### [STORY-120-004] Break Detection (5 pts, P0)

**As a** quality engineer
**I want** Mahalanobis distance-based divergence detection between cognitive states
**So that** adversarial drift and hallucinations are flagged as symmetry violations

**New files:**
- `backend/engines/sbe_detector.py` -- BreakDetector, detect_divergence(), BreakReport
- `tests/test_sbe_detector.py` -- 10+ tests

**Acceptance Criteria:**
- [ ] `detect_divergence(prior: CognitiveState, new_claim: str, mapper: HilbertMapper) -> BreakReport`
- [ ] Mahalanobis distance calculated between prior state and new claim embedding
- [ ] Threshold comparison: distance > config.distance_threshold triggers violation
- [ ] `BreakReport` dataclass: distance, threshold, violated, break_type, evidence, prior_coherence, new_coherence
- [ ] Break types: "adversarial_drift", "entropy_spike", "coherence_collapse", "orthogonal_jump"
- [ ] Results writable to `symmetry.symmetry_breaks` table (via repository pattern)

**Test Requirements:**
- [ ] Test file: `tests/test_sbe_detector.py`
- [ ] Minimum 10 tests
- [ ] **Assertion quality criteria:**
  - [ ] Known distance values verified (pre-computed fixtures)
  - [ ] Threshold boundary tested (just above/below)
  - [ ] All 4 break types have corresponding test
  - [ ] BreakReport fields validated individually
  - [ ] No real embedding model (mock mapper)

**Estimate:** 5 pts, High complexity

---

### [STORY-120-005] Async Command Dispatcher (5 pts, P1)

**As a** system architect
**I want** asyncio.TaskGroup-based parallel execution for CPU-bound SBE calculations
**So that** detection runs in parallel with generation without blocking the system

**New files:**
- `backend/engines/sbe_dispatcher.py` -- SBEDispatcher, SBETask, dispatch_parallel()
- `tests/test_sbe_dispatcher.py` -- 8+ tests

**Acceptance Criteria:**
- [ ] `SBEDispatcher` uses `asyncio.TaskGroup` for parallel SBE calculations
- [ ] `dispatch_parallel(claims: list[str], prior: CognitiveState) -> list[BreakReport]`
- [ ] Configurable concurrency limit (semaphore)
- [ ] Timeout per task (default 30s)
- [ ] Graceful cancellation on first critical break detected
- [ ] Event emission per completed detection

**Test Requirements:**
- [ ] Test file: `tests/test_sbe_dispatcher.py`
- [ ] Minimum 8 tests
- [ ] **Assertion quality criteria:**
  - [ ] Parallel execution verified (multiple results returned)
  - [ ] Timeout behavior tested
  - [ ] Cancellation tested
  - [ ] Concurrency limit respected (semaphore count)
  - [ ] No real embedding model

**Estimate:** 5 pts, Medium-High complexity

---

### Track B: Proof of Life (Content) -- 20 points

---

### [STORY-120-006] Lesson 003 Production (8 pts, P0)

**As a** learner
**I want** Lesson 003 "Quantum Bridge: Matrices, Gates, and Symmetry" fully produced
**So that** I can learn how linear algebra connects to quantum computing

**New files (14 sections):**
- `anomalon/.../lesson_003/en/003.06_x_gate.md`
- `anomalon/.../lesson_003/en/003.07_z_gate.md`
- `anomalon/.../lesson_003/en/003.08_hadamard.md`
- `anomalon/.../lesson_003/en/003.09_reversibility.md`
- `anomalon/.../lesson_003/en/003.10_circuit_model.md`
- `anomalon/.../lesson_003/en/003.12_groups.md`
- `anomalon/.../lesson_003/en/003.13_circle_group.md`
- `anomalon/.../lesson_003/en/003.14_su2_qubit_symmetry.md`
- `anomalon/.../lesson_003/en/003.15_noether.md`
- `anomalon/.../lesson_003/en/003.16_eigenvectors.md`
- `anomalon/.../lesson_003/en/003.17_measurement.md`
- `anomalon/.../lesson_003/en/003.18_entanglement_preview.md`
- `anomalon/.../lesson_003/en/003.19_tensor_product.md`
- `anomalon/.../lesson_003/en/003.20_summary.md`

**Pre-Existing Work:**
- Part I complete: 003.01-003.05 (5 sections)
- Part III partial: 003.11 (1 section)
- Archive v2 material: 12 files in `_archive/v2_symmetry/` (reusable for Part III)

**Acceptance Criteria:**
- [ ] All 20 sections in master outline have content files
- [ ] Content orchestrated through Monkey (expansion) -> Jester (compression) -> Pedagogy (validation)
- [ ] Each section has learning objectives (max 3 per section, Bloom's taxonomy verbs)
- [ ] Flashcards notebook updated (003_flashcards.ipynb)
- [ ] Problems notebook updated (003_problems.ipynb)

**Test Requirements:**
- [ ] Test type: integration (manual orchestration verification)
- [ ] Verified via Cartographer (STORY-120-007)
- [ ] **Assertion quality criteria:**
  - [ ] Each section file exists and is non-empty (L1)
  - [ ] Each section has markdown heading structure (L2)
  - [ ] Learning objectives use testable Bloom's taxonomy verbs

**Estimate:** 8 pts, High complexity

---

### [STORY-120-007] Cartographer Full Integration (5 pts, P1)

**As a** quality engineer
**I want** Lesson 003 verified against L1-L3 Cartographer checks
**So that** content claims are grounded in physical reality

**Modified files:**
- `tests/test_cartographer_validate.py` -- Extend with lesson-specific tests

**Pre-Existing Work:**
- `scripts/cartographer_validate.py` (387 lines) -- L1/L2/L3 validator ready
- `tests/test_cartographer_validate.py` (19 tests) -- foundation ready
- Sprint 119 cartographer schemas: `backend/engines/schemas/cartographer_schemas.py`

**Acceptance Criteria:**
- [ ] BLOB-2 claim format defined for Lesson 003 (outputs_produced list)
- [ ] Cartographer L1 passes: all 20 claimed lesson files exist
- [ ] Cartographer L2 passes: all 20 lesson files have valid schema (non-empty markdown)
- [ ] Congruence score >= 0.9
- [ ] Test file extended with lesson-specific BLOB-2 tests

**Test Requirements:**
- [ ] Test file: `tests/test_cartographer_validate.py` (extend existing)
- [ ] Minimum 6 new tests
- [ ] **Assertion quality criteria:**
  - [ ] Exact file count: 20 files claimed, 20 verified
  - [ ] Congruence score tested with `>= 0.9` threshold
  - [ ] L1 and L2 results validated separately
  - [ ] Failure case tested (missing file lowers score)

**Estimate:** 5 pts, Medium complexity

---

### [STORY-120-008] Pedagogy Validation (4 pts, P1)

**As a** curriculum designer
**I want** the pedagogy agent to review Lesson 003 content quality
**So that** the lesson meets educational quality standards before publication

**New files:**
- `.anomalon/sprints/120/pedagogy_review.md` -- Review artifact

**Acceptance Criteria:**
- [ ] Pedagogy agent reviews each section of Lesson 003
- [ ] 5-dimension rubric scores (Clarity, Accuracy, Prerequisites, Engagement, Atomicity)
- [ ] Overall score >= 3.0 AND no dimension < 2.0 (pass threshold)
- [ ] Prerequisite violations identified and flagged
- [ ] Improvement recommendations documented

**Test Requirements:**
- [ ] Test type: integration (agent review, manual orchestration)
- [ ] Test file: `.anomalon/sprints/120/pedagogy_review.md` (review artifact)
- [ ] **Assertion quality criteria:**
  - [ ] All 5 dimensions scored with textual justification
  - [ ] Each section individually assessed (20 sections)
  - [ ] Prerequisite chain validated against Lessons 001-002

**Estimate:** 4 pts, Medium complexity

---

### [STORY-120-009] WordPress E2E Test (3 pts, P2)

**As a** DevOps engineer
**I want** to verify the WordPress publisher works end-to-end
**So that** we can publish Lesson 003 as a WordPress draft

**New files:**
- `tests/test_wordpress_e2e.py` -- E2E tests

**Pre-Existing Work:**
- WordPress publisher: `mcp_servers/agents_mcp/content/publishers/wordpress.py` (284 lines)
- 8 unit tests: `tests/test_content_publishers.py`
- Docker compose: `ooutwire/docker-compose.yml`

**Acceptance Criteria:**
- [ ] E2E test creates a draft post via REST API (mocked or real)
- [ ] Post content includes LaTeX/MathJax conversion
- [ ] Test verifies post creation response (HTTP 201, post_id, url)
- [ ] Error cases tested (auth failure, missing credentials)
- [ ] Test skippable when Docker/WordPress unavailable

**Test Requirements:**
- [ ] Test file: `tests/test_wordpress_e2e.py` (new file)
- [ ] Minimum 6 tests
- [ ] **Assertion quality criteria:**
  - [ ] HTTP status code 201 checked
  - [ ] Post title and post_id verified
  - [ ] Draft status confirmed (status="draft")
  - [ ] Auth failure returns error result
  - [ ] LaTeX conversion verified in HTML output

**Estimate:** 3 pts, Low-Medium complexity

---

## Execution Order

```
Track A (SBE) and Track B (Content) run in parallel where possible.

BATCH 0 (Parallel foundations):
  STORY-120-001 (SBE Skeleton, 5pts)
  STORY-120-003 (Hilbert Mapping, 5pts)
  STORY-120-006 (Lesson 003 Production, 8pts)

BATCH 1 (Depends on 001+003):
  STORY-120-002 (Symmetry Schema, 3pts)
  STORY-120-004 (Break Detection, 5pts)

BATCH 2 (Depends on 004):
  STORY-120-005 (Async Dispatcher, 5pts)

BATCH 3 (Depends on 006):
  STORY-120-008 (Pedagogy Validation, 4pts)
  STORY-120-007 (Cartographer Integration, 5pts)
  STORY-120-009 (WordPress E2E, 3pts)
```

---

## New File Inventory (17+ files)

| File | Story | Purpose |
|------|-------|---------|
| `backend/engines/sbe.py` | 001 | SBE Engine + CognitiveState |
| `backend/engines/sbe_embedder.py` | 003 | HilbertMapper + text_to_hilbert |
| `backend/engines/sbe_detector.py` | 004 | BreakDetector + Mahalanobis distance |
| `backend/engines/sbe_dispatcher.py` | 005 | Async TaskGroup dispatcher |
| `alembic_sdlc/versions/120_001_symmetry_schema.py` | 002 | DB migration |
| `tests/test_sbe.py` | 001 | 12+ tests |
| `tests/test_sbe_embedder.py` | 003 | 10+ tests |
| `tests/test_sbe_detector.py` | 004 | 10+ tests |
| `tests/test_sbe_dispatcher.py` | 005 | 8+ tests |
| `tests/test_symmetry_schema.py` | 002 | 6+ tests |
| `tests/test_wordpress_e2e.py` | 009 | 6+ tests |
| 14 lesson section `.md` files | 006 | Lesson 003 content |

**Total minimum new tests:** 62+ (SBE: 46, Content/WP: 12+)

---

## Quality Gates

| Gate | Criteria | Threshold | Stories |
|------|----------|-----------|---------|
| G1 | Ruff lint | 0 errors on all new files | All SBE |
| G2 | pytest | All tests pass | All |
| G3 | Test count | >= 62 new tests across 6 test files | All |
| G4 | Engine registered | `from backend.engines import SymmetryBreakingEngine` | 001 |
| G5 | Content completeness (L1) | 20/20 lesson files exist | 006 -> 007 |
| G6 | Schema validity (L2) | 20/20 valid markdown | 006 -> 007 |
| G7 | Educational quality | Rubric >= 3.0, no dim < 2.0 | 008 |
| G8 | Congruence score | >= 0.9 | 007 |
| G9 | WordPress draft | E2E test passes | 009 |
| G10 | local_ci.py | All jobs pass | All |
| G11 | Pydantic round-trip | SBE schemas serialize/deserialize | 001+004 |
| G12 | Migration reversible | upgrade + downgrade clean | 002 |

---

## Verification

| Check | Command | Expected |
|-------|---------|----------|
| Ruff lint | `ruff check backend/engines/sbe*.py tests/test_sbe*.py tests/test_symmetry_schema.py tests/test_wordpress_e2e.py` | 0 errors |
| SBE tests | `pytest tests/test_sbe.py tests/test_sbe_embedder.py tests/test_sbe_detector.py tests/test_sbe_dispatcher.py tests/test_symmetry_schema.py -v` | 46+ pass |
| Content tests | `pytest tests/test_cartographer_validate.py tests/test_wordpress_e2e.py -v` | 12+ pass |
| Local CI | `python scripts/local_ci.py` | All gates pass |
| Lesson files | `ls anomalon/triangles_distinction_to_everything/lesson_003/en/003.*.md` | 21 files (20 sections + outline) |
| Engine import | `python -c "from backend.engines import SymmetryBreakingEngine"` | Success |

---

## Dependency Notes

- **sentence-transformers**: Added as `[sbe]` optional group. CI tests use MockHilbertMapper.
- **numpy**: Already a project dependency.
- **Sprint 119 foundation**: DiamondPressEngine, symmetry_hunter_schemas.py, cartographer_schemas.py all available.
- **Lesson 003 archive**: 12 v2_symmetry files available for Part III integration.

---

## Points Summary

| Track | Story | Points | Complexity |
|-------|-------|--------|------------|
| A (SBE) | 120-001 SBE Skeleton | 5 | High |
| A (SBE) | 120-002 Symmetry Schema | 3 | Medium |
| A (SBE) | 120-003 Hilbert Mapping | 5 | High |
| A (SBE) | 120-004 Break Detection | 5 | High |
| A (SBE) | 120-005 Async Dispatcher | 5 | Medium-High |
| B (Content) | 120-006 Lesson 003 | 8 | High |
| B (Content) | 120-007 Cartographer | 5 | Medium |
| B (Content) | 120-008 Pedagogy | 4 | Medium |
| B (Content) | 120-009 WordPress E2E | 3 | Low-Medium |
| | **Total** | **43** | |

---

## Deferred Items

| Item | Source | Disposition |
|------|--------|-------------|
| Tiered Inference Router | Sprint 121 | SBE uses Tier 1 only (sentence-transformers) |
| Local Llama-3 integration | Sprint 121 | Deferred -- SBE needs embedding model only |
| Sprint 119 PPT backfill | Sprint 119 | Delivered informally; acknowledge in Sprint 120 retrospective |
| Graphiti/Neo4j | 4+ deferrals | Out of scope; filesystem-first |
| Crystallizer Agent | 3+ deferrals | Blocked on execution_logs |
| BLOB Rename (Phase 2) | 3 deferrals | 703+ refs; not in scope |
