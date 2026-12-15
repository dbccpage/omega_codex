# BACKLOG

## OBJECTIVES

### O1: Wire up the Orchestration - Invoke
Based on **Story L1-001** in `epic_education_system.md` and the detailed specifications in `sprint_119_layer11_plan.md`, building the **Pipeline Agent Invoker** is the critical step to converting your architecture from a "Synchronous Masquerade" (text files) into a running engine.

This Python class acts as the "hand" that physically picks up an agent, puts it to work, tracks its truthfulness (BLOBs), and saves the result.

Here are the specific implementation steps:

### 1. Define the Data Contract (Tier 0 Types)
Before writing the logic, you must define the "shape" of the work to prevent data hallucination between phases.
*   **Action:** Create/Update `backend/orchestration/types.py` (or `backend/education/types.py`).
*   **Implement:**
    *   `PhaseConfig`: A Pydantic model containing `phase_name`, `agent_name`, `prompt_template`, and `input_data`.
    *   `PhaseResult`: A model containing `output_content`, `actual_duration`, `tokens_used`, and `status`.

### 2. Create the `PipelineAgentInvoker` Class
This is the core implementation. It must be a deterministic Python class, not an LLM prompt.
*   **File:** `backend/education/agent_invoker.py` (as referenced in Sprint 119 plans).
*   **Class:** `class PipelineAgentInvoker:`
*   **Dependencies:** Needs access to your `Agents MCP` (to fetch prompts) and `Sentinel` (to log BLOBs).

### 3. Implement the "Identity Loading" Logic
The Invoker must fetch the correct persona before execution. It shouldn't guess who the "Monkey" is; it must query the "Identity Provider."
*   **Logic:** Inside the `invoke()` method, call the MCP tool `get_agent_prompt(agent_name=config.agent_name)`.
*   **Why:** This retrieves the specific system prompt (e.g., "You are the Stochastic Generator...") from your `.anomalon/agents/` definitions.

### 4. Wire the BLOB Protocol (The "Conscience")
This is the most critical step for "Proof of Life." The Invoker automates the integrity check so the agent cannot "forget" to log it.
*   **Pre-Execution:** Call `submit_evaluation_start` (BLOB-1) with the agent's confidence score.
*   **Post-Execution:** Call `submit_evaluation_end` (BLOB-2) with the final status and artifact hash.
*   **Outcome:** This automatically calculates the **Brier Score** for every run, fulfilling the "Recursive Agentic Metrology" requirement.

### 5. Execute the Inference (The "Work")
The Invoker must send the combined System Prompt + Phase Input to the model.
*   **Action:** Call the LLM provider (e.g., Anthropic API or your local `task_router` if using Tiered Inference).
*   **Constraint:** Enforce **Structured Output** (JSON) where possible, or use the `Sentinel` to parse the raw text output into the `PhaseResult` format.

### 6. Integrate with the Pipeline Executor
Finally, connect the spark plug to the engine.
*   **File:** `backend/education/pipeline.py`.
*   **Action:** Locate the abstract `run_pipeline` method. Replace the `pass` or placeholder code with:
    ```python
    invoker = PipelineAgentInvoker(config=current_phase_config)
    result = invoker.execute()
    self.state_machine.transition(to=NEXT_PHASE, output=result)
    ```

### Summary of the "Invoker" Workflow
When you run this code, the following chain reaction occurs:
1.  **Orchestrator** says: "Run Phase 2 (Expand)."
2.  **Invoker** wakes up, calls MCP: "Who is the Monkey?"
3.  **Invoker** tells Sentinel: "Monkey starting work. Confidence: 0.9." (**BLOB-1**)
4.  **Invoker** calls LLM: "Monkey, expand this outline."
5.  **Invoker** receives text.
6.  **Invoker** tells Sentinel: "Work complete. Duration: 4s." (**BLOB-2**)
7.  **Invoker** returns data to the Orchestrator.

**Immediate Next Action:** Create `backend/education/agent_invoker.py` and implement the `execute` method to satisfy **Story L1-001**.