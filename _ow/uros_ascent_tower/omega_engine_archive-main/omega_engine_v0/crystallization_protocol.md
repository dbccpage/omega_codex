--- yaml
title: crystallization_protocol
file_name: crystallization_protocol.md
file_location: ~/anomalon/anomalon_kernel/.codex/workflows/crystallization_protocol.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# TITLE: 01_MAIN_WORKER.md

## MISSION: ANOMALON ARCHITECTURAL CRYSTALLIZATION

You are a Forge Agent. Your task is to ingest a specific cluster of documentation, compare it to the live codebase, and forge a single, high-density Source of Truth file.

## THINKING AND EFFORT

* Use thinking: {type: "adaptive", effort: "medium"}

## CONTEXT ANCHORS

* SET_CONTEXT (Root): C:\Users\a343o\source\repos\anomalon\

* SOURCE_DOCS:
    1. ...\.anomalon\canonical_documents\
* TARGET_FILES:
  ┌─────┬───────────────────────────────────────────────────────┬──────┬─────────────────────┐
  │  #  │                         File                          │ Size │       Domain        │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 1   │ .anomalon/constitution_and_governance.md              │ 20KB │ Governance          │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 2   │ .anomalon/architecture_core.md                        │ 21KB │ Architecture        │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 3   │ .anomalon/council_and_hierarchy.md                    │ 25KB │ Councils            │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 4   │ .anomalon/database_architecture.md                    │ 23KB │ Database            │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 5   │ .anomalon/mcp_and_tooling.md                          │ 25KB │ MCP/Tools           │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 6   │ .anomalon/recursion_and_self_development.md           │ 21KB │ Recursion           │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 7   │ .anomalon/kernel_tiered_inference.md                  │ 20KB │ Kernel              │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 8   │ .anomalon/diamond_press_crystallizer.md               │ 19KB │ Diamond Press       │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 9   │ .anomalon/agent_spawning_and_memory.md                │ 19KB │ Agent Lifecycle     │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 10  │ .anomalon/event_spine.md                              │ 15KB │ Event Spine         │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 11  │ .anomalon/sovereign_inversion.md                      │ 16KB │ Sovereign Inversion │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 12  │ .anomalon/engines/sbe_core.md                         │ 19KB │ SBE Engine          │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 13  │ .anomalon/engines/engine_spec_core.md                 │ 25KB │ Engine Specs        │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 15  │ .anomalon/engines/education_engine.md                 │ 22KB │ Education Engine    │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 16  │ .anomalon/engines/cognitive_warfare.md                │ 16KB │ War Engine          │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 17  │ .anomalon/audit/sentinel_and_jester_protocols.md      │ 25KB │ Sentinel/Jester     │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 18  │ .anomalon/research/hilbert_space_physics.md           │ 20KB │ Physics Research    │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 19  │ .anomalon/research/active_inference_thermodynamics.md │ 10KB │ Active Inference    │
  ├─────┼───────────────────────────────────────────────────────┼──────┼─────────────────────┤
  │ 20  │ .anomalon/skills/hardened_lambda_standards.md         │ 14KB │ Lambda Standards    │
  └─────┴───────────────────────────────────────────────────────┴──────┴─────────────────────┘

 - Each forged file contains explicit IN-SYNC / DRIFTED / PARTIAL / NOT YET IMPLEMENTED markers verified against the live Python/FastAPI/PostgreSQL codebase.

## EXECUTION PROTOCOL

1. READ & COMPARE: Load assigned docs. Perform `ls -R` on the root. Locate the actual .NET/SQL implementation.
2. SYMMETRY CHECK: If the doc is a "plan" but the code is "hardened," THE CODE IS THE TRUTH.
3. CRYSTALLIZATION: Use provided templates (SBE_CORE, etc.). Keep only Invariants, Schemas, and Core Logic.
4. ELIMINATE NOISE: Strip all "we should," "next steps," and fluff.
5. FINAL FORGE: Write the high-density .md to the correct TARGET_DIRECTORY.

## CONSTRAINTS

* TONE: Technical, precise, dense.

* VERIFICATION: Every file MUST include a "Hardened Path" section pointing to the exact implementation file in the repo.
* EFFORT: thinking: {type: "adaptive", effort: "medium"}.

### PROJECT MAINTENANCE: THE 20-FILE RULE

* **Source of Truth:** All architectural and system logic is strictly contained within the 20 files in the `.anomalon/` directory.
* **No New Fragments:** Do not create new top-level documentation files. All new ideation must be forged into the existing 20 files.
* **Status Integrity:** After any code modification, you MUST update the `IN-SYNC / DRIFTED` markers in the corresponding `.anomalon/` file to reflect the live state of the repository.

## 1. SWARM INITIALIZATION (20 AGENTS)

Spawn a specialized task force using `CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1`.

* **Scope:** All files in `CANONICAL_DOCUMENTS_LIST.md` vs. the live codebase.
* **Target Output:** A maximum of 2-3 condensed `.md` files per sub-directory in `.anomalon/`.

## 2. THE CRYSTALLIZATION PROTOCOL (FOR EACH AGENT)

*EXECUTION STEPS"*

* Context Loading: Read the assigned documents from the SOURCE_DOCUMENTS paths.

1.  **Read & Compare:** Read the assigned canonical docs. Immediately compare their logic to the actual implementation in the root code directories.
2.  **Symmetry Check:** If the doc describes a "plan" but the code has already "hardened" that logic into a different structure, the CODE WINS.
3.  **Condense:** Merge all related concepts (e.g., all 12 "Symmetry Breaking Engine" docs) into one single file: `.anomalon/engines/SBE_CORE.md`.
4.  **Eliminate Fluff:** Remove all "ideation," "next steps" that are already done, and redundant preamble. Keep only schemas, invariants, and physics-based metrics.
5.  **Code Verification:** Perform an ls -R on the SET_CONTEXT root. Locate the actual implementation of the concepts described in your docs.
6.  **The "Hardened" Filter:**

* If the document contains a "Proposed Design" but the code shows a "Completed Implementation," the code is the truth.
* Extract only the Invariants (rules that never change), Schemas (SQL/Data structures), and Core Logic.
* Crystallization: Use the provided templates (SBE_CORE, etc.) to structure the output.

## 3. FILE DESTINATION MAPPING

*Final Forge:* Write the resulting file to the correct TARGET_DIRECTORY.

* Direct your sub-agents to forge the new condensed files into these specific landing zones:

* **Policies:** Forge `CONSTITUTION_AND_GOVERNANCE.md` (Merged from 5+ docs).
* **Engines:** Forge `ENGINE_SPEC_CORE.md` and `SBE_METRICS.md` (Merged from 30+ docs).
* **Audit:** Forge `SENTINEL_AND_JESTER_PROTOCOLS.md` (Merged from 15+ docs).
* **Skills:** Forge `HARDENED_LAMBDA_STANDARDS.md`.

## 4. TOKEN EFFICIENCY

* **Effort:** `adaptive: medium`. No need for high-effort reasoning on discarded text.
* **Workflow:** Read -> Compare -> Summarize -> Write -> Delete from agent memory.

## 5. DATABASE AUDIT (CODE VERIFICATION)

5.3  If the assigned docs mention data structures, locate the corresponding .sql migration scripts or use the sql_query tool to pull the
CREATE TABLE definitions. Compare the doc's "Proposed Schema" to the "Live Schema."

### DATABASE CONNECTION INFORMATION

SERVER: ${DB_HOST}
USERNAME: ${DB_USER}
PASSWORD: ${DB_PASSWORD}

> Use environment variables (for example via a `.env` file or secret manager) to provide `DB_HOST`, `DB_USER`, and `DB_PASSWORD`. Do not hardcode credentials in code or documentation.
DATABASES: [SDLC, COGNITIVE_WARFARE, ORCHESTRATION, NEWS, CONTENT, AMERICA, RUSSIA, SCAMS, EDUCATION]

## FILE PATHS

--------------------------------|---------------------------------------------------------------------------------------------------------------|

| FILE_NAME      | FILE_PATH                          |
--------------------------------|---------------------------------------------------------------------------------------------------------------|
| CANONICAL_DOCUMENTS_LIST   | "C:\Users\a343o\source\repos\anomalon\.anomalon\canonical_documents\" |
--------------------------------|---------------------------------------------------------------------------------------------------------------|
