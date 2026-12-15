# Sprint 104 Kickoff: Contracts, Registry & Governance

**Date**: 2026-02-04  
**Facilitator**: Scrum Master  
**Status**: PLANNING

---

## Sprint Goal

**Establish machine-readable contracts for engines, skills, and agents. Formalize council governance structures.**

---

## Business Context

Per architecture roadmap:

- Sprint 103 (✓): Orchestration database consolidation
- **Sprint 104**: Contracts & registry (P1 items)
- Sprint 105: Calibration & observability (P2 items)

---

## Sprint Scope

### In Scope

1. **Engine Registry**
   - Create `sub_engines` table
   - Add Thanatos L4 teams (Ares, Aspis, Phylax, Akrites)
   - Link engines to councils

2. **Council Governance**
   - Define council meeting structure (3 curators + secretary)
   - Create `council_meeting_engine` design
   - Add research_engine for UNIV

3. **Skill Manifests**
   - Define YAML schema for skill contracts
   - Convert top 10 skills to manifest format

4. **Agent Governance**
   - Assign top 50 agents to councils
   - Define testing requirements

5. **Documentation Cleanup**
   - Consolidate misc_docs to .anomalon
   - Archive outdated docs

### Out of Scope

- Lesson content (Sprint 067)
- Calibration schema (Sprint 105)
- Jupyter notebook agent (Sprint 105+)

---

## Success Criteria

- [ ] Sub-engines table populated with 10+ entries
- [ ] Thanatos L4 teams in database
- [ ] Council meeting structure documented
- [ ] 10 skills with manifest files
- [ ] 50 agents assigned to councils
- [ ] misc_docs consolidated or archived

---

## Risks

| Risk | Mitigation |
|------|------------|
| Scope creep | Hard limit on engine registry scope |
| Agent assignment takes too long | Batch assign by pattern matching |
| Skill manifest complexity | Start with minimal schema |

---

## Dependencies

- **Prerequisite**: Sprint 103 (✓ Complete)
- **Blocks**: Sprint 105 (Calibration)

---

## Points Estimate

**21 points**

---

## Team

| Role | Agent |
|------|-------|
| Scrum Master | orchestrator |
| Architect | sadc-lead |
| Reviewer | blackrod |

---
> *"Contracts make chaos deterministic."*
