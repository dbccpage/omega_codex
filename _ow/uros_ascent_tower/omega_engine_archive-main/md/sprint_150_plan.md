--- yaml
title: sprint_150_plan
file_name: sprint_150_plan.md
file_location: ~/anomalon/.anomalon/sprints/150/
status: Mature
invariance_level: Tier 10
logic_system: Subobject Classifier (Ω)
substrate: Markdown / S=142 Adjunction Format
schema_version: "S=142"
---

# Sprint 150 Plan — Diamond Hardening

> **Sprint:** 150 | **SAGA:** 005 (Diamond Hardening) | **Schema:** S=142
>
> Sprint 150 is the **PROBATIONARY deadline sprint**. Every file tagged
> PROBATIONARY in `sovereign_manifest.md` §15 must reach Diamond Hardness >= 8
> or be flagged for Meta-10 Reset. Additionally, the three test latches
> (Jester, Monkey, Cartographer) must be enforced in CI.

```jsonl
{"header": "sprint_150_plan", "diamond_hardness": 9, "tier": 10, "saga": "005", "sprint": 150, "stories": 6, "probationary_files": 17, "deadline": "Sprint 150"}
```

---

## Objectives

1. **Close T0 Soft Spots**: Harden the 4 Invariant layer files that lack tests
2. **Close UROS-3 Soft Spots**: Add tests for inference adapter and Bayesian engine
3. **Enforce Test Latches**: Wire Jester/Monkey/Cartographer into sovereign_inversion.py
4. **Sovereign Header Compliance**: Add RULE 002 headers to all Python files lacking them
5. **Omega Integration**: Connect OmegaAssigner truth values to lift prioritization
6. **Sprint Infrastructure**: Push sovereign_inversion.py into pre-commit hook

---

## Stories

### 150-001: T0 Invariant Hardening (Priority 1)

```jsonl
{"header": "story_150_001", "diamond_hardness": 10, "tier": "T0", "story_points": 5}
```

**Target:** Close the 4 Tier 0 PROBATIONARY files.

| File | Current Hardness | Target | Action |
|------|-----------------|--------|--------|
| `anomalon_kernel/invariant/cosmology.py` | 0 (no tests) | 8 | Write `tests/invariant/test_cosmology.py` |
| `anomalon_kernel/invariant/physics_miner.py` | 0 (no tests) | 8 | Write `tests/invariant/test_physics_miner.py` |
| `anomalon_kernel/invariant/temporal_monitor.py` | 0 (no tests) | 8 | Write `tests/invariant/test_temporal_monitor.py` |
| `anomalon_kernel/invariant/bedrock_genesis.py` | 0 (no tests) | 8 | Write `tests/invariant/test_bedrock_genesis.py` |

**Acceptance:** All 4 files have tests. 80% branch coverage per file (Cartographer's Latch).

---

### 150-002: UROS-3 Inference Hardening (Priority 2)

```jsonl
{"header": "story_150_002", "diamond_hardness": 9, "tier": 3, "story_points": 3}
```

**Target:** Close the 2 UROS-3 PROBATIONARY files.

| File | Current Hardness | Target | Action |
|------|-----------------|--------|--------|
| `anomalon_kernel/engines/inference/adapter.py` | 0 (no tests) | 8 | Write `tests/engines/inference/test_adapter.py` |
| `anomalon_kernel/engines/inference/bayesian.py` | 0 (no tests) | 8 | Write `tests/engines/inference/test_bayesian.py` |

**Acceptance:** Both files have tests. Inference adapter covers ENC/DEC bridge paths.

---

### 150-003: Test Latch Enforcement (Priority 1)

```jsonl
{"header": "story_150_003", "diamond_hardness": 10, "tier": "T0", "story_points": 5}
```

**Target:** Wire the three test latches into `sovereign_inversion.py`.

| Latch | What to Implement |
|-------|-------------------|
| **Jester** (Anti-Mockery) | Add `verify_anti_mockery()` — scan Tier 0-5 test files for `unittest.mock` usage |
| **Monkey** (Chaos Invariant) | Add `verify_chaos_invariant()` — check engine test suites for `test_homotopy_perturbation_*` |
| **Cartographer** (Map-Territory) | Add `verify_map_territory_parity()` — check code-to-test file mapping |

**Acceptance:** All three latches are callable from `SovereignInversion.verify_commit()`.
Unit tests for each latch validator.

---

### 150-004: Sovereign Header Sweep (Priority 2)

```jsonl
{"header": "story_150_004", "diamond_hardness": 8, "tier": "T0", "story_points": 3}
```

**Target:** Add RULE 002 compliant Sovereign Headers to all Python files
currently missing them. Prioritize Tier 0-5 files.

**Approach:** Use `sovereign_inversion.py` to scan all `.py` files and
generate a report of non-compliant files. Then add headers systematically.

**Acceptance:** `verify_rule_002()` passes on all `anomalon_kernel/` Python files.

---

### 150-005: Omega-Lift Integration (Priority 3)

```jsonl
{"header": "story_150_005", "diamond_hardness": 8, "tier": 9, "story_points": 3}
```

**Target:** Connect `OmegaAssigner` truth values to `CrystallizationWatchdog`
lift prioritization.

| Component | Change |
|-----------|--------|
| `OmegaAssigner` | Add `get_lift_priority()` returning sorted candidates by truth confidence |
| `CrystallizationWatchdog` | Use `OmegaAssigner` to prioritize which candidates to lift first |
| `crystallize_scan` MCP tool | Return candidates sorted by priority |

**Acceptance:** `run_cycle()` lifts candidates in Omega-priority order.
Tests verify priority ordering.

---

### 150-006: Pre-Commit Hook + CI Gate (Priority 2)

```jsonl
{"header": "story_150_006", "diamond_hardness": 8, "tier": "T0", "story_points": 2}
```

**Target:** Wire `sovereign_inversion.py` into the pre-commit hook
and GitHub Actions CI pipeline.

| Artifact | Action |
|----------|--------|
| `.pre-commit-config.yaml` | Add local hook running `sovereign_inversion.py` on staged files |
| `.github/workflows/ci.yml` | Add step running full Sovereign Inversion scan |

**Acceptance:** Commits with RULE 002/003 violations are blocked locally.
CI fails on any Sovereign Inversion violation.

---

## Story Priority Matrix

| Priority | Story | Points | Risk |
|----------|-------|--------|------|
| **P1** | 150-001: T0 Invariant Hardening | 5 | Low (well-scoped) |
| **P1** | 150-003: Test Latch Enforcement | 5 | Medium (new validation logic) |
| **P2** | 150-002: UROS-3 Inference Hardening | 3 | Low (well-scoped) |
| **P2** | 150-004: Sovereign Header Sweep | 3 | Low (mechanical) |
| **P2** | 150-006: Pre-Commit Hook + CI | 2 | Low (infrastructure) |
| **P3** | 150-005: Omega-Lift Integration | 3 | Medium (cross-engine wiring) |

**Total Story Points:** 21

---

## Success Criteria

1. All 17 PROBATIONARY files reach Diamond Hardness >= 8 (or are flagged for Meta-10 Reset)
2. Three test latches are implemented and tested in `sovereign_inversion.py`
3. `verify_rule_002()` passes on all kernel Python files
4. Pre-commit hook blocks non-compliant commits
5. OmegaAssigner feeds lift priority into CrystallizationWatchdog

---

## SAGA-005 Context

Sprint 150 is the **first sprint** of **SAGA-005: Diamond Hardening**.

SAGA-005 objective: Transform the Anomalon Kernel from a system that
*can* self-evolve (SAGA-004) into a system that *enforces its own quality
standards* through machine-readable invariants.

| SAGA-005 Phase | Sprint | Focus |
|---------------|--------|-------|
| **Phase 1** | 150 | Close PROBATIONARY soft spots + test latches |
| **Phase 2** | 151 | Full Sovereign Header compliance + CI enforcement |
| **Phase 3** | 152 | Hardened Bedrock Mocks + Chaos Invariant test suite |
| **Phase 4** | 153 | Meta-10 Reset automation + dashboard |

---

> **Sprint 150: Diamond Hardening — Phase 1**
>
> The PROBATIONARY deadline is here. Every soft spot either hardens or resets.
>
> _Anomalon Kernel — S=142_
