# Sprint 103-0 Kickoff: Architecture Cleanup & BLOB Migration

**Date**: 2026-02-04  
**Facilitator**: Scrum Master  
**Status**: PLANNING  
**Source**: Sprint 103 Retrospective Action Items

---

## Sprint Goal

**Complete cleanup from Sprint 103: Add unit tests, migrate BLOB system to filesystem, and formalize agent spawning protocol.**

---

## Business Context

Sprint 103 retrospective identified critical gaps:

1. **0% test coverage** on new Engine methods
2. **Workflow violation**: Single-agent pretending to be multiple roles
3. **BLOB system** needs migration from database to filesystem for simplicity

Per ooutwire directive (2026-02-04):
> "Create sprint plans before we change anything. You have a vibe coder's mental illness it seems."

---

## Sprint Scope

### In Scope

1. Unit tests for `Engine.run_once`, `run_forever`, `stop`, `sign_result`
2. Unit tests for Orchestration models (Mission, AgentReport, SentinelAudit)
3. BLOB system migration: DB → Filesystem
4. Update MCP server to use file-based BLOB handler
5. Deterministic prediction generation (mitigate LLM prediction gaming)
6. Formalize agent spawning protocol with execution logging

### Out of Scope

- Feature work (Job Engine, Education, etc.)
- New engine implementations
- Database schema migrations

---

## Risk: LLM Prediction Gaming

**Issue**: If we let the LLM generate predictions, it can:

- Game the Brier Score by hedging (always predict 0.5)
- Go nuts at any time, making calibration meaningless
- Undermine the entire Hamiltonian Dynamics framework

**Mitigation**:

- Use Python-generated predictions based on historical data
- Predictions come from templates, not LLM imagination
- Track prediction source (LLM vs. Python) in BLOB metadata

---

## Success Criteria

- [ ] ≥80% test coverage on new Engine methods
- [ ] All orchestration models have unit tests
- [ ] BLOB templates stored in `.anomalon/blobs/templates/`
- [ ] BLOB1/BLOB2 written to `anomalon/2_agent_spawn_despawn_blobs/`
- [ ] MCP server uses file-based handler
- [ ] Prediction source tracked in BLOBs

---

## Risks

| Risk | Mitigation |
| :--- | :--- |
| Breaking existing BLOB functionality | Keep DB handler as fallback |
| Test coverage gaps | Use pytest-cov with threshold |
| Time pressure | Focus on critical paths first |

---

## Dependencies

- **Prerequisite**: Sprint 103 (COMPLETE)
- **Blocks**: All feature sprints (103-0 must complete first)

---

## Points Estimate

**15 points** (from Sprint 103 retrospective)

---
> *"First the plan. Then the work. Never the reverse."*
