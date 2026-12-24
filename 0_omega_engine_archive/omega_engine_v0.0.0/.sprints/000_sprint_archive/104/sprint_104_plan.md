# Sprint 104: Contracts, Registry & Governance

**Source:** Sprint 103 Retrospective + Architecture Roadmap
**Date:** 2026-02-04
**Status:** PLANNING
**Type:** Infrastructure Sprint

---

## Sprint Goal

> Establish machine-readable contracts for engines, skills, and agents. Formalize council governance structures including Thanatos L4 teams and council meeting protocols.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-104-001: Create sub_engines table | 3 | P0 | sadc-lead | Engine Registry |
| STORY-104-002: Add Thanatos L4 teams | 3 | P0 | def-lead | Council Hierarchy |
| STORY-104-003: Council meeting structure | 5 | P1 | gov-lead | Governance |
| STORY-104-004: Research engine | 2 | P1 | erc-lead | UNIV Requirements |
| STORY-104-005: Skill manifest schema | 3 | P1 | sadc-lead | Contracts |
| STORY-104-006: Convert top 10 skills | 5 | P2 | batch | Contracts |
| STORY-104-007: Agent council assignment | 3 | P2 | batch | Governance |
| STORY-104-008: misc_docs consolidation | 3 | P2 | doc-lead | Cleanup |

**Total Points:** 27

---

## Stories

### STORY-104-001: Create Sub-Engines Table

**As a** system architect
**I want** a sub_engines table in orchestration database
**So that** parent engines can have child engines with clear hierarchy

#### Acceptance Criteria

- [ ] Create `orchestration.engines.sub_engines` table
- [ ] Add FK constraint to parent `engines.engines`
- [ ] Insert war_engine sub-engines (red_team, blue_team)
- [ ] Insert development_engine sub-engines (testing, review, devops)
- [ ] Insert education_engine sub-engines (pedagogy, teaching, learning, domain)
- [ ] Insert content_engine sub-engines (manim, atomizer, publishing)

#### Technical Notes

```sql
CREATE TABLE orchestration.engines.sub_engines (
    sub_engine_id SERIAL PRIMARY KEY,
    parent_engine_id INT REFERENCES engines.engines(engine_id),
    code VARCHAR(100) UNIQUE NOT NULL,
    name VARCHAR(200) NOT NULL,
    description TEXT,
    created_at TIMESTAMP DEFAULT NOW()
);
```

Parent engine IDs:

- war_engine = 10
- development_engine = 2
- education_engine = 3
- content_engine = 1

#### Test Requirements

- [ ] Test type: SQL verification
- [ ] Validation: `SELECT COUNT(*) FROM engines.sub_engines;` returns 15+

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-104-002: Add Thanatos L4 Teams

**As a** governance lead
**I want** four L4 teams under Thanatos council
**So that** security and operations capabilities are properly organized

#### Acceptance Criteria

- [ ] Insert Ares (RED) team - attack simulations
- [ ] Insert Aspis (BLUE) team - defense
- [ ] Insert Phylax (NOC) team - 24/7 operations center
- [ ] Insert Akrites (JSOC) team - tier-one special operations
- [ ] All teams have parent_council_id = Thanatos
- [ ] Update council hierarchy documentation

#### Technical Notes

Thanatos council_id from database: need to query `SELECT council_id FROM agents.councils WHERE council_code = 'DEF';`

Teams structure:

```
Thanatos (DEF) [L3]
├── Ares (RED) — Attack simulations, exploits
├── Aspis (BLUE) — Defense, protection
├── Phylax (NOC) — 24/7 operations center
└── Akrites (JSOC) — Tier-one special operations
```

#### Test Requirements

- [ ] Test type: SQL verification
- [ ] Validation: 4 councils with parent matching Thanatos ID

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-104-003: Council Meeting Structure

**As a** council member
**I want** formalized meeting protocols
**So that** council governance flows properly through hierarchy

#### Acceptance Criteria

- [ ] Document 3 curators + secretary pattern
- [ ] Define meeting schedule by council level
- [ ] Create council_meeting_engine design spec
- [ ] Add council-meeting workflow to `.agent/workflows/`
- [ ] Create GOVERNANCE.md in `.anomalon/`

#### Technical Notes

Meeting structure (all councils):

- Procurator (Chair) — drives agenda
- 1st Curator (Oracle) — ensures compliance
- 2nd Curator (Jester) — entropy/challenge
- Secretary — records, flows up

Schedule:

| Level | Frequency | Flows To |
|-------|-----------|----------|
| L4 | Ad-hoc | Parent L3 |
| L3 | Daily | Parent L2 |
| L2 | Weekly | L1 |
| L1 | Weekly | (root) |

Engine: cron-like trigger for scheduled meetings

#### Test Requirements

- [ ] Test type: Document review
- [ ] Validation: GOVERNANCE.md exists with complete spec

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-104-004: Research Engine

**As a** university council member
**I want** a dedicated research engine
**So that** research projects can be properly orchestrated through faculties

#### Acceptance Criteria

- [ ] Insert research_engine to orchestration.engines
- [ ] Link to UNIV council (Panepistimion)
- [ ] Define department sub-engines (physics, math, philosophy)
- [ ] Document research workflow

#### Technical Notes

Research workflow:

1. Research project submitted
2. Route to appropriate department
3. Department team executes
4. Results feed to education_engine

Sub-engines:

- physics_research
- math_research
- philosophy_research

#### Test Requirements

- [ ] Test type: SQL verification
- [ ] Validation: Engine exists with council_abbrev = UNIV

#### Estimate

- Points: 2
- Complexity: Low

---

### STORY-104-005: Skill Manifest Schema

**As a** skill author
**I want** a standardized YAML schema for skills
**So that** skills have machine-readable contracts

#### Acceptance Criteria

- [ ] Create MANIFEST_SCHEMA.md in `.anomalon/skills/`
- [ ] Define required fields (name, version, inputs, outputs)
- [ ] Define optional fields (constraints, engine, council)
- [ ] Create example manifest
- [ ] Create validation script

#### Technical Notes

Schema:

```yaml
name: skill-name
version: 1.0
engine: engine_code
council: council_abbrev
inputs:
  - name: input_name
    type: string | list | object
    required: true | false
outputs:
  - name: output_name
    type: string | list | object
constraints:
  max_tokens: 4000
  requires_approval: false
```

#### Test Requirements

- [ ] Test type: Schema validation
- [ ] Validation: Example manifest passes validation

#### Estimate

- Points: 3
- Complexity: Medium

---

### STORY-104-006: Convert Top 10 Skills

**As a** engine operator
**I want** top 10 skills converted to manifest format
**So that** engines can reliably invoke skills

#### Acceptance Criteria

- [ ] sprint-planning manifest
- [ ] sprint-retrospective manifest
- [ ] pedagogy-improvement manifest
- [ ] writer-agent manifest
- [ ] fact-check manifest
- [ ] code-review manifest
- [ ] test-generation manifest
- [ ] image-generation manifest
- [ ] video-producer manifest
- [ ] jupyter-notebook manifest

#### Technical Notes

Location: `.anomalon/skills/manifests/`

Each manifest file: `{skill-name}.manifest.yaml`

#### Test Requirements

- [ ] Test type: File existence + validation
- [ ] Validation: 10 manifest files, all pass schema validation

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-104-007: Agent Council Assignment

**As a** governance auditor
**I want** top 50 agents assigned to councils
**So that** agent work is governed by appropriate councils

#### Acceptance Criteria

- [ ] Add council_abbrev column to agents table (if not exists)
- [ ] Query top 50 agents by usage/importance
- [ ] Pattern match agents to councils by role
- [ ] Update agents with council_abbrev
- [ ] Verify no orphan agents in top 50

#### Technical Notes

Pattern matching heuristics:

- `*-dev*` → SADC
- `*-qa*` → SADC
- `*-writer*` → MKRS
- `*-research*` → ERC
- `*-physics*` → UNIV
- `*-security*` → DEF
- `scrum*` → GOV

#### Test Requirements

- [ ] Test type: SQL verification
- [ ] Validation: `SELECT COUNT(*) FROM agents.agents WHERE council_abbrev IS NOT NULL;` >= 50

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-104-008: misc_docs Consolidation

**As a** documentation maintainer
**I want** misc_docs consolidated or archived
**So that** documentation is organized and current

#### Acceptance Criteria

- [ ] Copy COUNCIL_ORCHESTRATION_SYSTEM.md → GOVERNANCE.md
- [ ] Copy AGENT_SPAWNING_PROTOCOL.md → SPAWNING.md
- [ ] Archive: ENGINE_MIGRATION_GUIDE.md, SPRINT_ROADMAP_AUDIT.md
- [ ] Archive: sprint_roadmap_066_085.md
- [ ] Delete superseded docs
- [ ] Verify misc_docs is empty or archived

#### Technical Notes

Files in misc_docs:

- AGENT_SPAWNING_PROTOCOL.md (6KB) → KEEP
- ARCHITECTURE_STANDARDIZATION_BLUEPRINT.md → DELETE (superseded)
- COUNCIL_ORCHESTRATION_SYSTEM.md (4KB) → KEEP
- COUNCIL_RISK_AND_MITIGATION.md → ARCHIVE
- DOMAIN_DISINTEGRATION_AUDIT.md → DELETE
- ENGINE_LIB_STRUCTURAL_AUDIT.md → DELETE
- ENGINE_MIGRATION_GUIDE.md → ARCHIVE
- ENGINE_PIPELINE_REALITY_CHECK.md → DELETE
- SPRINT_ROADMAP_AUDIT.md → ARCHIVE
- sprint_roadmap_066_085.md (23KB) → ARCHIVE

#### Test Requirements

- [ ] Test type: Directory listing
- [ ] Validation: Core docs in `.anomalon/` root

#### Estimate

- Points: 3
- Complexity: Low

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Sub-engines count | >= 15 | Pending |
| Thanatos teams | = 4 | Pending |
| Skill manifests | = 10 | Pending |
| Agents assigned | >= 50 | Pending |
| GOVERNANCE.md exists | Yes | Pending |

---

## Out of Scope

- Lesson content creation (Sprint 067)
- Calibration schema (Sprint 105)
- Jupyter notebook agent implementation (future)
- Council meeting engine implementation (design only)

---

*Sprint 104 plan created 2026-02-04*
