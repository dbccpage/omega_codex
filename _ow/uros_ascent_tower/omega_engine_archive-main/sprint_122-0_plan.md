# Sprint 122-0: Cleanup Sprint

**Source:** Sprint 122 Retrospective Action Items
**Date:** 2026-02-06
**Points:** 10

## Sprint Goal

> Address Sprint 122 retrospective action items: branch discipline, subagent lint, Python 3.14 compatibility, CLI dry-run test, and formal docs enforcement.

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-122-0-001: Subagent Post-Merge Lint/Format | 2 | P2 | SADC | Retro Action #1 |
| STORY-122-0-002: Branch Discipline Enforcement | 2 | P1 | Blackrod | Retro Action #2 |
| STORY-122-0-003: Python 3.14 Numpy Compatibility | 2 | P2 | DevOps | Retro Action #3 |
| STORY-122-0-004: CLI Dry-Run Integration Test | 2 | P2 | QA | Retro Action #4 |
| STORY-122-0-005: Formal Sprint Docs Enforcement | 2 | P1 | Blackrod | Retro Action #5 |

## Stories

### STORY-122-0-001: Subagent Post-Merge Lint/Format

**As a** sprint orchestrator
**I want** automatic lint/format cleanup after subagent code merges
**So that** subagent output meets project quality standards without manual intervention

### STORY-122-0-002: Branch Discipline Enforcement

**As a** process enforcer
**I want** one-branch-per-sprint rule enforced in sprint planning
**So that** sprints don't accumulate on shared branches

### STORY-122-0-003: Python 3.14 Numpy Compatibility

**As a** developer
**I want** numpy imports guarded or numpy added to Python 3.14 environment
**So that** tests pass on all supported Python versions

### STORY-122-0-004: CLI Dry-Run Integration Test

**As a** QA engineer
**I want** an integration test that invokes the CLI dry-run command
**So that** the full pipeline path is tested end-to-end

### STORY-122-0-005: Formal Sprint Docs Enforcement

**As a** process enforcer
**I want** sprint execution blocked without formal planning documents
**So that** retrospectives always have proper context

### STORY- PYDANTIC CREATE JSON WORKFLOW BLOBS
How are we creating JSON workflows now, .anomalon/workflows/ or sldc.agents.workflows or whatever?

The Upgrade: Pydantic (The "AI Scientist" Approach)
Instead of switching to YAML (which requires rewriting your Engine loader) or sticking to raw JSON (which hurts your eyes), you should adopt the Pydantic pattern highlighted in the "Technology Radar" and "Agents SDK".
Don't write JSON by hand. Write Python classes that export JSON.
This is the "Hardened Lambda" approach:
1. Define the Schema in Python:
2. Generate the Artifact: You act as the "Sovereign". You write the Python definition, run a script, and it saves sprint_planning.json.
    ◦ Benefit: You get autocomplete and type checking in your IDE.
    ◦ Benefit: You can use comments in Python.
    ◦ Benefit: The DevelopmentEngine still reads the clean, generated JSON.
Summary Recommendation
1. Keep the JSON Format: It is already wired into your DevelopmentEngine and ExecuteWorkItemHandler. Changing it now is a waste of velocity.
2. Stop Hand-Editing .txt Files: Rename sprint_planning.txt to sprint_planning.json immediately. The current .txt extension confuses tooling.
3. Implement pydantic Definitions (Tier 0): Execute Story 122-002 (Content Quality Gate) principles here. Define the workflow in Python, export to JSON, and let the Engine execute the JSON. This satisfies the Cartographer's need for a rigorous "Map".
Answer: JSON is the best technical fit for your current engine, but Pydantic-generated JSON is the best authoring experience. Do not switch to YAML; it introduces ambiguity that your Sentinel cannot afford.
