--- yaml
title: reference
file_name: reference.md
file_location: ~/anomalon/anomalon_kernel/infrastructure/observability/reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Anomalon Triad: The Playbook

## 1. Quick Reference: Severity Scale

| Level | Meaning | Example |
|---|---|---|
| **CRITICAL** | System is broken or unsafe NOW | Infinite loop in production, SQL injection |
| **HIGH** | Will break under realistic conditions | Race condition, missing error handler |
| **MEDIUM** | Design debt, will cause pain later | God class, missing tests |
| **LOW** | Style/convention, won't break anything | Magic number, naming inconsistency |

## 2. Zoom Decision Matrix

| RED finds | GREEN fixes | BLUE says | Action |
|---|---|---|---|
| 3+ CRITICAL | Redesign needed | | STAY at this zoom, repeat |
| 1-2 HIGH | All patched + tested | | ZOOM IN to weakest area |
| Only MEDIUM/LOW | All patched | | ZOOM IN or next tier |
| Nothing found | N/A | | Mark CONVERGED, move on |
| Same crack 3 rounds | Can't fix | | Mark as DEBT, move on |

## 3. The Zoom Ladder

Round | Tier | RED Focus
--- | --- | ---
**ZOOM 1 (System)** | All | "Do the tiers exist and connect?"
**ZOOM 2 (Tier)** | Tier X | "Does this tier do what it claims?"
**ZOOM 3 (Module)** | File X | "Does this file fulfill its contract?"
**ZOOM 4 (Function)** | Func X | "Does this lambda do one thing correctly?"
**ZOOM 5 (Line)** | Line X | "Is this expression the simplest correct form?"

### Tier Map

| Tier | Name | Artifacts | Status |
|---|---|---|---|
| **0** | Constants | `rules_registry.md`, `lambda_registry.jsonl` | Exists |
| **1** | Lambdas | `lambda_router.py`, `@lambda_kernel` | Exists (Partial) |
| **2** | Vector DB | Vertex AI | Installing |
| **3** | AST Auditor | `sovereign_code_auditor.py`, `complexity.py` | Exists (42 detectors) |
| **4** | Evolution | `metabolism.py` (Watcher) | Implementation Started |
| **5** | Sonnet Triage | Triage Prompt | Design Only |
| **6** | Opus Forge | Rule Synthesis Prompt | Design Only |
| **7** | Meta-Prompt | `p_sovereign_recursive_engine.md` | Exists |
| **8** | Language Gate | Python ceiling | In Prompt |
| **9** | Ruliad | Convergence | This Doc |

## 4. Convergence Criteria

The cycle STOPS when ALL of these are true:

- [ ] ZOOM 1 score ≥ 90%
- [ ] ZOOM 2 score ≥ 85%
- [ ] ZOOM 3 score ≥ 80%
- [ ] Zero CRITICAL cracks open
- [ ] Zero phantom lambdas
- [ ] 3 consecutive rounds where RED finds only LOW severity issues
- [ ] BLUE declares CONVERGED for 3 consecutive rounds

## 5. The Round Cycle

1. **🔴 RED (Jeremy)**: Attacks (Destructive). Found cracks.
2. **🟢 GREEN (LLM 1)**: Fixes (Constructive). Patched cracks.
3. **🔵 BLUE (LLM 2)**: Audits (Reflexive). Scorecard update.
