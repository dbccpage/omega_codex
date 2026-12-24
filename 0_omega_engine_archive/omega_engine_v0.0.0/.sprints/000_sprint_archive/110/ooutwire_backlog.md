# BACKLOG

## OBJECTIVES


### O1: Sprint 110: Memory + Distribution

**Theme:** "The System Remembers"
**Points:** 20 (capped)
**Goal:** Filesystem memories + Lesson 003 published

| Story | Points | Description |
|-------|--------|-------------|
| 110-001 | 5 | **Confucius Filesystem Memories** — Hindsight notes, calibration history |
| 110-004 | 3 | **Sentinel Automated L3** — AUTO level enforcement for Brier > 0.30 |
| 110-005 | 2 | **EFF Manual Baseline** — Assign Utility (1-10) to all active agents |

**Exit Criteria:**
- [ ] `.anomalon/calibration/` has agent memory files
- [ ] Sentinel auto-logs warnings without human approval

===

### O2: .anomalon/skills
- Is this a legitimate way to manage skills? C:\Users\a343o\source\repos\anomalon\.anomalon\skills\manifests\
- .anomalon/skills should match .claude/skills/ as much as possible

---

### O3: Build the damn orchestration layer, pipelines, engines, workflows, agents, and skills, sentinels, blackrod's team etc
This outline integrates the **Anomalon Recursive Cognition Architecture**, the **Agents MCP Server**, and the new **Claude Code Agent Teams** capability.

The core architectural shift here is treating **Claude Code** not just as a coding tool, but as the **runtime environment** for your Council Agents (Logos, Techne, etc.), while your **Python Orchestrator** and **Postgres DB** serve as the "World State" and "Memory."

### **Phase 1: The Hardened "Body" (Infrastructure & Schema)**
*Objective: Define the "Territory" so agents cannot hallucinate progress.*

1.  **Database Topology (PostgreSQL 18)**
    *   **`sdlc` DB**: The registry of identity and governance.
        *   `agents.agents`: Stores Agent IDs, prompts, and Council membership.
        *   `agents.skills`: Stores skill definitions and "Hardened Lambdas."
        *   `sentinel.blobs`: Stores `BLOB-1` (Predictions) and `BLOB-2` (Outcomes) for calibration.
        *   `sentinel.observations`: The "Event Spine" tracking all state changes.
    *   **`orchestration` DB**: The registry of work.
        *   `orch.work_units`: Discrete tasks assigned to agents.
        *   `pipelines.definitions`: Defining the flow (e.g., `lesson_development`).

2.  **Tiered Inference Architecture**
    *   **Tier 0 (Deterministic):** Python functions for regex/parsing (e.g., `extract_metadata`).
    *   **Tier 1 (Micro-Models):** Local routing models (e.g., Qwen2.5-0.5B) to classify intent.
    *   **Tier 3 (Cloud):** Claude Code Agent Teams for high-stakes reasoning.

---

### **Phase 2: The Agents MCP Server (The Identity Provider)**
*Objective: Allow Claude Code to dynamically "load" specific agent personas.*

1.  **Agent Loader Tools**
    *   `get_agent_prompt(agent_name)`: Fetches the system prompt from `sdlc.agents` or `.claude/agents/*.md`.
    *   `find_expert(topic)`: Semantically searches the agent registry.
    *   `assign_skill_to_agent(agent, skill)`: Dynamic capability injection.

2.  **Team Definitions (New for Parallel Agents)**
    *   Create a `teams.json` or DB table defining Council structures.
    *   **Example Team: "The Lesson Factory"**
        *   *Lead:* `education_engine` (Orchestrator)
        *   *Teammate 1:* `monkey` (Stochastic Generator)
        *   *Teammate 2:* `jester` (Entropy Injector)
        *   *Teammate 3:* `sentinel` (Compressor)

---

### **Phase 3: Orchestrating Agent Teams in Claude Code**
*Objective: Utilize parallel context windows for "Council" debates.*

**Enable Feature:** Set `CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS=1`.

#### 1. The "Spawn Council" Pattern
Instead of a single chat, you will invoke a **Claude Code Team** to act as a specific Engine.

*   **User Command:** `/spawn-team lesson-factory "Create Lesson 005 on Complex Numbers"`
*   **Claude Code (Lead) Action:**
    1.  Queries MCP: `get_team_config("lesson-factory")`.
    2.  Spawns 3 Teammates in parallel:
        *   **Monkey:** Context loaded with `lesson_005_draft.md`.
        *   **Jester:** Context loaded with "Red Team" protocols.
        *   **Sentinel:** Context loaded with "50 Remarks of Relevance".
    3.  **Coordination:** The Lead Agent assigns tasks to teammates via the shared task list.

#### 2. The Debate Workflow (Opponent Processing)
*   **Step A:** Lead assigns Monkey to draft content.
*   **Step B:** Monkey finishes; Lead assigns Jester to critique Monkey's output.
*   **Step C:** Lead assigns Sentinel to compress the result into a "Hardened Lambda."
*   **Step D:** Lead submits `BLOB-2` to the MCP server with the Brier score.

#### 3. Handling Permissions & Context
*   **Permissions:** Run the Lead with `--dangerously-skip-permissions` if in a sandboxed env; teammates inherit this.
*   **Communication:** Teammates message each other directly (e.g., Jester messages Monkey: "This logic is fragile").

---

### **Phase 4: The Sentinel & Blackrod (The Immune System)**
*Objective: Enforce the "Constitution" and "Economic Fitness."*

1.  **The Sentinel (Observation)**
    *   **Passive Monitoring:** Connect a `sentinel_poller` service that watches `sentinel.observations`.
    *   **Integration:** Use **Claude Code Hooks** (`PostToolUse`) to auto-log every tool call to the Sentinel DB.

2.  **Blackrod (Enforcement)**
    *   **Economic Fitness Function (EFF):** Blackrod calculates $EFF = \frac{Yield}{Cost}$ after every sprint.
    *   **The Kill Switch:** If EFF < 1.0, Blackrod (via MCP tool `enforce_blackrod`) locks the agent's ability to be spawned by the Team Lead.
    *   **Bullshit Re-Education:** If `cartographer` detects drift (Map $\neq$ Territory), Blackrod forces a training loop.

---

### **Phase 5: Recursion & Self-Improvement**
*Objective: The system improves its own code.*

1.  **Autoskill (Meta-Learner)**
    *   Run `/autoskill` at the end of every Claude Code session.
    *   It scans the session log for corrections ("No, don't use X, use Y").
    *   It updates the `SKILL.md` files in `.claude/skills/`.

2.  **Symmetry Hunter (Structure)**
    *   Periodically scans all `SKILL.md` files.
    *   Detects "broken invariants" (e.g., a skill missing a required "Constraints" section).
    *   Auto-generates PRs to fix structural asymmetry.

---

### **Execution Workflow Summary**

1.  **Define Reality:** Update `DATABASE.md` and `SCHEMA.md` (The Territory).
2.  **Register Agents:** Add Monkey, Jester, Sentinel definitions to MCP Server.
3.  **Start Work:**
    *   Terminal: `claude` (with Teams enabled).
    *   Prompt: "Activate the **War Engine**. Spawn a Red Team (Jester) and Blue Team (Sentinel) to audit the `News Engine` code for hallucinations."
4.  **Parallel Execution:**
    *   Claude spawns Jester & Sentinel.
    *   They work in parallel panes (if using tmux) or background threads.
    *   Lead Agent aggregates findings.
5.  **Crystallization:**
    *   Lead Agent calls `submit_evaluation_end` (BLOB-2).
    *   Autoskill updates `skills/audit/SKILL.md` based on what was missed.

This structure allows you to use **Claude Code Agent Teams** as the high-speed "CPU" of your system, while the **Anomalon Database/MCP** acts as the "Motherboard" that ensures safety, memory, and governance.


