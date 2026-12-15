# Sprint 103: The Orchestration Bridge

**Goal**: Align the Anomalon Council Ecosystem with the Antigravity Agent Manager Panel.

## 1. Objective

Enable the Antigravity Code Agent to act as the "Orchestration Host" for our 1->2->4->N council system.

## 2. Blockers

- Antigravity Panel does not automatically load `SKILL.md` or `.md` agent definitions.
- The `agents_mcp` workflow engine is powerful but detached from the current Mission Panel UI.

## 3. The Strategy

We will implement an **"In-Project Orchestration Layer"**.

1. **Universal Router (`.claude/agents/router.md`)**: A markdown-based dispatcher that defines the routing logic for all agents.
2. **Meta-Skill Loader**: A skill that allows the Code Agent to dynamically read and adopt any skill from `/.claude/skills/`.
3. **Orchestration Agent (`.claude/agents/orchestrator.md`)**: A master agent that manages multi-agent "Missions" using the panel's Reasoning Log.

## 4. Implementation Plan

- [ ] Create `router.md` describing all Council Agents and their "Mission Panel" invocation patterns.
- [ ] Create `skill-loader` skill to "ingest" our specific SDLC skills into the active reasoning loop.
- [ ] Update `.anomalon/sprints/103/` with formal workflow documents.
- [ ] Test a "Cross-Council Mission" via the Antigravity Panel using the new router.

---
> *The UI is a window; the project files are the engine. We bridge them.*
