# Sprint 104: Backlog

## Epic 1: Engine Registry

### Story 1.1: Sub-engines Table

**Points:** 3
**Assignee:** sadc-lead

Create `orchestration.engines.sub_engines` table.

**Tasks:**

- [ ] Create table schema
- [ ] Insert war_engine sub-engines
- [ ] Insert development_engine sub-engines
- [ ] Insert education_engine sub-engines
- [ ] Insert content_engine sub-engines

**Acceptance:**

- [ ] Table exists with 15+ entries
- [ ] FK to parent engine works

---

### Story 1.2: Thanatos L4 Teams

**Points:** 3
**Assignee:** def-lead

Add 4 teams to Thanatos council.

**Tasks:**

- [ ] Insert Ares (RED)
- [ ] Insert Aspis (BLUE)
- [ ] Insert Phylax (NOC)
- [ ] Insert Akrites (JSOC)
- [ ] Update council docs

**Acceptance:**

- [ ] 4 teams in sdlc.agents.councils
- [ ] Parent = Thanatos (id=6)

---

## Epic 2: Council Governance

### Story 2.1: Council Meeting Structure

**Points:** 5
**Assignee:** gov-lead

Define meeting structure for all councils.

**Tasks:**

- [ ] Document 3 curators + secretary pattern
- [ ] Define meeting schedule by level
- [ ] Create council_meeting_engine design
- [ ] Add meeting workflow to .agent/workflows/

**Acceptance:**

- [ ] GOVERNANCE.md created
- [ ] Workflow file exists

---

### Story 2.2: Research Engine

**Points:** 2
**Assignee:** erc-lead

Add research_engine for UNIV.

**Tasks:**

- [ ] Insert engine to orchestration.engines
- [ ] Define sub-engines (by department)
- [ ] Document workflow

**Acceptance:**

- [ ] Engine exists in DB
- [ ] Linked to UNIV council

---

## Epic 3: Skill Manifests

### Story 3.1: Manifest Schema

**Points:** 3
**Assignee:** sadc-lead

Define YAML schema for skill contracts.

**Tasks:**

- [ ] Create schema definition
- [ ] Document required fields
- [ ] Create example manifest
- [ ] Add validation script

**Acceptance:**

- [ ] Schema documented in .anomalon/skills/MANIFEST_SCHEMA.md

---

### Story 3.2: Convert Top 10 Skills

**Points:** 5
**Assignee:** batch

Convert highest-use skills to manifest format.

**Skills:**

1. sprint-planning
2. sprint-retrospective
3. pedagogy-improvement
4. writer-agent
5. fact-check
6. code-review
7. test-generation
8. image-generation
9. video-producer
10. jupyter-notebook

**Acceptance:**

- [ ] 10 skill manifests created

---

## Epic 4: Agent Governance

### Story 4.1: Council Assignment

**Points:** 3
**Assignee:** batch

Assign top 50 agents to councils.

**Tasks:**

- [ ] Add council_abbrev column to agents
- [ ] Pattern-match by agent name/role
- [ ] Verify assignments

**Acceptance:**

- [ ] 50 agents have council_abbrev
- [ ] No orphan agents in top 50

---

## Epic 5: Cleanup

### Story 5.1: misc_docs Consolidation

**Points:** 3
**Assignee:** doc-lead

Consolidate or archive misc_docs.

**Tasks:**

- [ ] Keep: COUNCIL_ORCHESTRATION_SYSTEM → GOVERNANCE.md
- [ ] Keep: AGENT_SPAWNING_PROTOCOL → SPAWNING.md
- [ ] Archive: ENGINE_MIGRATION_GUIDE, roadmaps
- [ ] Delete: superseded docs

**Acceptance:**

- [ ] misc_docs empty or archived
- [ ] Core docs in .anomalon root

---

## Summary

| Epic | Points |
|------|--------|
| Engine Registry | 6 |
| Council Governance | 7 |
| Skill Manifests | 8 |
| Agent Governance | 3 |
| Cleanup | 3 |
| **Total** | **27** |
