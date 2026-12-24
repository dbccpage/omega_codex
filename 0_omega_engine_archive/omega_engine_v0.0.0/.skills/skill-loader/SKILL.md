---
name: skill-loader
description: "Dynamically injects instructions and patterns from project SKILL.md files into the active reasoning loop. Use to 'impersonate' specialized agents or utilize domain-specific skills that are not globally loaded."
---

# Skill Loader (Dynamic Context Ingestion)

This skill allows the Code Agent to dynamically extend its capabilities by reading and adopting the contents of the `/.claude/` directory.

## When to Activate

- When directed by the `router` agent to "assume persona X."
- When starting a task that requires specialized domain knowledge (e.g., `magic-gap-measurement`, `epistemic-audit`).
- When a user asks: "use the X skill."

## Procedure

### Step 1: Scan the Repository

Identify the target definition(s):

- **Agents**: `/.claude/agents/*.md`
- **Skills**: `/.claude/skills/*/SKILL.md`

### Step 2: Ingest the Definition

Read the file and extract the following:

- **Prime Directives**: Adopt these as hard constraints for the current mission.
- **Tone/Persona**: Adjust communication style accordingly.
- **Hard Gates/Checklists**: Apply these to all deliverables.
- **Specific Tools/Commands**: Note any project-specific commands (e.g., `psql` queries, CLI tools).

### Step 3: Announce Absorption

Inform the user (or the reasoning log):
> "I have loaded the `[Agent/Skill Name]` definition. I am now operating under its Prime Directives."

### Step 4: Execute & Verify

Perform the task using the newly loaded context. Verify against the skill's `Quality Gates` or `Validation Checklist`.

## Core Locations

- **Local Agents**: `c:\Users\a343o\source\repos\anomalon\.claude\agents\`
- **Local Skills**: `c:\Users\a343o\source\repos\anomalon\.claude\skills\`
- **Mirror**: `c:\Users\a343o\source\repos\anomalon\.anomalon\`

---
> *Knowledge is a state of play—load the board before you move.*
