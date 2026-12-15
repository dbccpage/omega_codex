# Backlog: Memory Systems Implementation

**Sprint:** 112
**Status:** Pending Debate
**Date:** 2026-02-05
**Prepared by:** Claude Opus 4.5

---

## Overview

This backlog contains stories for implementing Anomalon's memory layer based on the research in `research_memory_systems.md`. Stories are organized by phase and priority.

---

## Phase 1: Naming & Structure (Foundation)

### STORY-112-001: Rename BLOB to Commitment/Outcome
**Priority:** P0
**Points:** 2
**Dependencies:** None

**Description:**
Rename BLOB-1 to "Commitment" and BLOB-2 to "Outcome" across codebase and documentation.

**Acceptance Criteria:**
- [ ] Update PROTOCOLS.md with new terminology
- [ ] Update SENTINEL.md with new terminology
- [ ] Rename MCP tools: `submit_commitment`, `submit_outcome`
- [ ] Update database column comments (if applicable)
- [ ] Update all synthesis docs in sprint 200

---

### STORY-112-002: Create Calibration Directory Structure
**Priority:** P0
**Points:** 3
**Dependencies:** STORY-112-001

**Description:**
Create `.anomalon/calibration/` directory structure for storing Commitments and Outcomes as JSON files.

**Acceptance Criteria:**
- [ ] Directory structure: `.anomalon/calibration/agents/{agent_name}/`
- [ ] JSON schema for commitment files
- [ ] JSON schema for outcome files
- [ ] File naming convention: `{date}_{task_code}_commitment.json`
- [ ] Migration script for existing BLOB data (if any)

---

### STORY-112-003: Create Memories Directory Structure
**Priority:** P1
**Points:** 2
**Dependencies:** None

**Description:**
Create `.anomalon/artifacts/memories/` directory structure for Confucius-style notes.

**Acceptance Criteria:**
- [ ] Directory structure as specified in research doc
- [ ] Template files for each note type (strategies.md, conventions.md, hindsight.md)
- [ ] README explaining the structure

---

## Phase 2: Confucius-Style Note-Taking

### STORY-112-004: Design Note-Taking Agent
**Priority:** P1
**Points:** 5
**Dependencies:** STORY-112-003

**Description:**
Design the note-taking agent that distills execution traces into persistent Markdown notes.

**Acceptance Criteria:**
- [ ] Agent definition in `.claude/agents/note-taker.md`
- [ ] Skill definition in `.claude/skills/note-taking/SKILL.md`
- [ ] Triggers defined (post-task, post-sprint, on-failure)
- [ ] Output format specification
- [ ] Integration with Autoskill (for hindsight notes)

---

### STORY-112-005: Implement Hindsight Note Extraction
**Priority:** P1
**Points:** 5
**Dependencies:** STORY-112-004

**Description:**
Implement automatic extraction of failure modes into hindsight notes.

**Acceptance Criteria:**
- [ ] Detect task failures from Outcomes
- [ ] Extract root cause analysis
- [ ] Generate structured Markdown hindsight note
- [ ] Store in `.anomalon/artifacts/memories/agents/{agent}/hindsight/`
- [ ] Link to related Commitment/Outcome files

---

### STORY-112-006: Implement Strategy Note Updates
**Priority:** P2
**Points:** 3
**Dependencies:** STORY-112-004

**Description:**
Update agent strategy notes based on successful patterns.

**Acceptance Criteria:**
- [ ] Detect repeated successful patterns
- [ ] Propose strategy note updates
- [ ] Require approval before writing (like Autoskill)
- [ ] Track strategy note version history via git

---

## Phase 3: Graphiti/Neo4j Integration

### STORY-112-007: Neo4j Local Development Setup
**Priority:** P1
**Points:** 3
**Dependencies:** None

**Description:**
Configure Neo4j for local development via Docker.

**Acceptance Criteria:**
- [ ] Docker Compose service for Neo4j 5.26+
- [ ] Environment variables for connection
- [ ] Health check script
- [ ] Documentation in CLAUDE.md or dev setup guide

---

### STORY-112-008: Graphiti MCP Server Integration
**Priority:** P1
**Points:** 5
**Dependencies:** STORY-112-007

**Description:**
Enable Graphiti MCP server for Claude Code integration.

**Acceptance Criteria:**
- [ ] Add Graphiti MCP server to `.claude/mcp.json`
- [ ] Configure Neo4j connection
- [ ] Test episode ingestion
- [ ] Test entity search
- [ ] Document available tools

---

### STORY-112-009: Define Anomalon Entity Ontology
**Priority:** P2
**Points:** 5
**Dependencies:** STORY-112-008

**Description:**
Define custom Pydantic models for Anomalon-specific entities in Graphiti.

**Acceptance Criteria:**
- [ ] Entity types: Agent, Task, Skill, Sprint, Lesson, Error
- [ ] Relationship types: EXECUTED, LEARNED, FAILED, DEPENDS_ON
- [ ] Temporal properties on all edges
- [ ] Example queries for common use cases

---

### STORY-112-010: Episode Ingestion Pipeline
**Priority:** P2
**Points:** 8
**Dependencies:** STORY-112-008, STORY-112-009

**Description:**
Implement automatic ingestion of execution traces into Graphiti as episodes.

**Acceptance Criteria:**
- [ ] Hook into execution log generation
- [ ] Extract entities from traces
- [ ] Create relationships between entities
- [ ] Handle conflict resolution
- [ ] Test temporal queries

---

## Phase 4: Integration & Verification

### STORY-112-011: Cartographer Integration with Memory
**Priority:** P1
**Points:** 5
**Dependencies:** STORY-112-002, STORY-112-008

**Description:**
Integrate Cartographer with memory systems for verification.

**Acceptance Criteria:**
- [ ] Cartographer can query filesystem memories
- [ ] Cartographer can query Graphiti for entity verification
- [ ] Congruence check includes memory state
- [ ] Flag discrepancies between memories and execution

---

### STORY-112-012: Memory Query Routing
**Priority:** P2
**Points:** 5
**Dependencies:** STORY-112-003, STORY-112-008

**Description:**
Implement query routing that selects filesystem vs Graphiti based on query type.

**Acceptance Criteria:**
- [ ] Query classifier (audit vs semantic vs relationship)
- [ ] Filesystem adapter for Markdown queries
- [ ] Graphiti adapter for graph queries
- [ ] Unified response format
- [ ] Fallback when one system unavailable

---

## Phase 5: Migration & Bootstrap

### STORY-112-013: Bootstrap Graphiti from Existing Artifacts
**Priority:** P3
**Points:** 8
**Dependencies:** STORY-112-010

**Description:**
Backfill Graphiti knowledge graph from existing sprint retrospectives, SKILL.md files, and other artifacts.

**Acceptance Criteria:**
- [ ] Parse sprint retrospectives for lessons learned
- [ ] Extract entity mentions from SKILL.md files
- [ ] Create historical episodes with appropriate timestamps
- [ ] Verify graph integrity after bootstrap
- [ ] Document bootstrap process

---

## Summary

| Phase | Stories | Total Points |
|-------|---------|--------------|
| 1. Foundation | 3 | 7 |
| 2. Note-Taking | 3 | 13 |
| 3. Graphiti | 4 | 21 |
| 4. Integration | 2 | 10 |
| 5. Migration | 1 | 8 |
| **Total** | **13** | **59** |

---

## Dependencies Graph

```
STORY-112-001 (Naming)
      ↓
STORY-112-002 (Calibration Structure)
      ↓
STORY-112-011 (Cartographer Integration) ←──┐
                                            │
STORY-112-003 (Memories Structure)          │
      ↓                                     │
STORY-112-004 (Note-Taking Agent)           │
      ↓                                     │
STORY-112-005 (Hindsight Notes)             │
STORY-112-006 (Strategy Notes)              │
                                            │
STORY-112-007 (Neo4j Setup)                 │
      ↓                                     │
STORY-112-008 (Graphiti MCP) ───────────────┘
      ↓
STORY-112-009 (Entity Ontology)
      ↓
STORY-112-010 (Episode Ingestion)
      ↓
STORY-112-012 (Query Routing)
      ↓
STORY-112-013 (Bootstrap)
```

---

## Open Questions (Pending Debate)

1. **Priority of Graphiti vs Filesystem:** Should we implement filesystem-only first, then add Graphiti? Or parallel tracks?

2. **Note-Taking Trigger:** After every task, only on failure, or manually invoked?

3. **Approval Gates:** Should strategy note updates require human approval like Autoskill?

4. **Neo4j Hosting:** Docker local only, or also provision managed instance for CI/prod?

5. **Entity Granularity:** How fine-grained should entities be? (e.g., function-level or file-level?)

---

*Backlog prepared. Awaiting debate and prioritization.*

— Claude Opus 4.5, Sprint 112
