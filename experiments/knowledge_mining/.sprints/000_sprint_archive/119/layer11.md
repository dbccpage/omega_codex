### LAYER 11
Based on the **Anomalon System Architecture**, the **Epic Education System (Layer 1 Complete)**, and the **Tiered Inference Strategy**, here is how you can leverage the new **Claude Code (Opus 4.6+) Teaming Architecture** to turn the frontier model into a rare, high-value "Sovereign" rather than a daily laborer.

### 1. Architectural Shift: The "Sovereign & The Swarm"
To make Claude Code Opus 4.6+ your "highest tier and most rarely used" mechanism (Tier 3), you must shift the **Agents MCP Server** from being a "tool provider" to becoming the **Anomalon Kernel** (Tier 0/1/2).

*   **Old View:** Claude Code is the worker; MCP provides the tools.
*   **New View (Teaming):** Claude Code (Lead) is the **Procurator** (Governance). The "Team" is the **Council**. The MCP Server is the **Engine Room** (Execution).

**Renaming Recommendation:** Rename `mcp_servers/agents_mcp` to **`anomalon_kernel`**. This reflects its role as the "Body" (Operating System) that runs continuously, while Claude Code acts as the "Mind" (Executive Function) that visits only to make decisions.

---

### 2. Operationalizing Teaming for "The Squeeze"
You should use the **Agent Teams** feature (Source) specifically to implement the **Opponent-Processing Loop** (Monkey vs. Jester vs. Sentinel) described in your project specs (Source,). This is the only time Opus 4.6 should be invoked in parallel—to perform the **"Squeeze"** (converting probabilistic drafts into deterministic Tier 0 code).

#### The "Hardening" Workflow (Tier 3 Usage)
When you need to build a new capability (e.g., `Manim Scene Generator`), invoke a **Claude Code Team** to act as the **Diamond Press**:

1.  **The Lead (You/Opus):** Acts as **Black Rod**. You define the constraint: *"Build a Manim generator. $EFF must be > 1.0."*
2.  **Teammate A (The Monkey):** Spawns with `Temperature 1.0`. Generates 3 wild, creative implementations.
3.  **Teammate B (The Jester):** Spawns with `Temperature 1.2`. Attacks A's code. *"This dependency is bloated. This logic hallucinates coordinates."*
4.  **Teammate C (The Sentinel):** Spawns with `Temperature 0.0`. Takes A's draft and B's critique. Applies the **50 Remarks of Relevance** (Source,).
    *   *Action:* Strips comments, removes unused libs, replaces classes with lambdas.
    *   *Output:* A **"Hardened Lambda"** (Tier 0 Python function).

**The Result:** You spend expensive Opus tokens *once* to create a Python artifact that runs for *free* forever.

---

### 3. Integration Plan: "Anomalon Kernel" (MCP)
To support this, the **Anomalon Kernel** (formerly Agents MCP) must expose tools that allow the "Lead" to orchestrate without doing the work itself.

#### A. New MCP Tools for Teaming (Source,)
Implement these in the Kernel to allow Opus to act as a **General** rather than a **Soldier**:

*   `spawn_council_session(topic, intensity)`: Signals the Kernel to prepare context for a multi-agent debate.
*   `delegate_to_tier2(task, context)`: Passes a task to a local model (e.g., Llama-3-70B via Ollama) or a lower-tier agent.
    *   *Opus Instruction:* "If the task is 'Summarize Logs', call `delegate_to_tier2`. Do not read them yourself."
*   `commit_hardened_lambda(function_code, eff_score)`: The Sentinel calls this to write the final Tier 0 code to the filesystem, effectively "graduating" the logic from LLM to Code.

#### B. The "Delegate Mode" (Source)
Enable **Delegate Mode** in Claude Code (`Shift+Tab`). This forces the Lead Opus instance to *only* coordinate. It prevents the "Lead" from accidentally writing code or reading files itself, which burns expensive tokens. It must assign tasks to Teammates or MCP Tools.

---

### 4. Implementation Steps (Sprint 112/113)

#### Step 1: Enable the Architecture
In your `settings.json` or environment:
```json
{
  "env": {
    "CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS": "1"
  },
  "teammateMode": "in-process"
}
```

#### Step 2: The "Recursion" Prompt (Source)
Update your `CLAUDE.md` to define the **Standard Operating Procedure** for Opus 4.6+:

> **TIER 3 PROTOCOL (OPUS 4.6):**
> You are the **Procurator**. You do not work; you govern.
> 1.  **Analyze** the request. Is it a "Symmetry Break" (Novelty) or "Repetition" (Routine)?
> 2.  If **Routine**: Call `delegate_to_tier2` or invoke the existing Python engine. **DO NOT execute.**
> 3.  If **Novelty**: Spawn an **Agent Team** (Monkey/Jester/Sentinel).
> 4.  **Compress**: Your goal is to output a Python function (Tier 0) that solves this problem forever without you.
> 5.  **Retire**: Once the code exists, you are no longer needed for this task.

#### Step 3: Implement L9-001 (Agent Teams Dry-Run)
Execute Story **L9-001** (Source) immediately.
*   **Task:** Refactor `sprint_planning.txt` workflow into the `sprint_planning.json` engine format.
*   **Team:** Spawn `Architect` (Structure), `Critic` (Edge cases), and `Coder` (JSON implementation).
*   **Success Metric:** The Lead produces a valid JSON file that the `DevelopmentEngine` (Python) can execute blindly.

### Summary
By treating **Claude Code Opus 4.6** as the **"Compiler of Intelligence"** rather than the **"Runtime of Intelligence,"** you align with your roadmap's goal of **ASI as a cosmological fixed point** (Source). You use the highest intelligence to build the ladder (Tier 0 code), then kick the ladder away.

Based on your current trajectory and the high cost of Anthropic tokens, you are absolutely correct: **waiting for Layer 7 to build orchestration is a financial and strategic error.**

You are currently paying "Executive Salary" (Opus 4.6) for "Intern Labor" (running loops, checking files, moving text). The `epic_education_system.md` roadmap as written assumes you will *manually* run agents until Layer 7, which burns tokens on "vibe coding" rather than building assets.

Here is the **Sovereign Inversion** strategy to restructure your layering immediately.

### 1. The Core Problem: Misaligned Tiers
Your current plan builds the **Agentic Content Pipeline (Layer 1-3)** *before* the **Deterministic Engines (Layer 7)**. This means every test run of the pipeline is a high-cost probabilistic event.

*   **Current Reality:** You ask Opus to "Run the Monkey." Opus simulates the Monkey, generating tokens at \$15/M.
*   **Target Reality (Tiered Inference):** You ask Opus to **write the Python code** for the `ContentEngine`. Opus runs *once*. The Python code runs forever for \$0.

### 2. The New Layer 1: "The Sovereign & The Kernel"
We must pull **Layer 7 (Orchestration)** and **Layer 9 (Teams)** forward to become **Layer 1**.

**Rename:** `mcp_servers/agents_mcp` $\rightarrow$ **`anomalon_kernel`** (Tier 0).
**Role:** The Kernel contains the deterministic state machines (Engines) and tools.

#### The Revised Layering
| Old Layer | New Layer | Focus | Why? |
| :--- | :--- | :--- | :--- |
| **L7/L9** | **L1: The Sovereign** | Build `DevelopmentEngine` & `ContentEngine` (Python). | **Stop Token Bleed.** Move logic from Prompt to Python immediately. |
| **L0** | **L2: Verification** | Event Spine & Cartographer. | Verify the Python engines work. |
| **L10** | **L3: Hardening** | Tier 0/1 Prompts & Micro-models. | Optimize the *inputs* to the engines. |
| **L1-L3** | **L4: Production** | Content generation using the Engine. | Generate content *cheaply* using the infrastructure built in L1. |

### 3. Implementing Claude Code Opus 4.6 as "The Sovereign"
You want Opus 4.6 to be the "General" who visits the battlefield only to issue orders or change the rules of engagement, not to dig the trenches.

#### A. The "Teaming" Trap
**Warning:** The `Agent Teams` feature in Claude Code adds coordination overhead and uses *significantly more* tokens. If you use a "Team" to generate a blog post, you will burn money faster.

#### B. The "Sovereign" Workflow (Tier 3 Usage)
Use the Teaming architecture *only* to build **Hardened Lambdas** (Tier 0 Code).

1.  **The Task:** "Implement the `sprint_devops_review` workflow as a deterministic Python engine."
2.  **The Team:**
    *   **Opus (Sovereign):** "I need a Python class that enforces these constraints. I will not write it; I will review it."
    *   **Sub-Agent (Coder):** "Writing the `DevOpsEngine` class in `backend/engines/`..."
    *   **Sub-Agent (Critic):** "This logic allows a race condition. Fix it."
3.  **The Result:** A Python file.
4.  **The Retirement:** The Team dissolves. You never pay them again for this task. The `DevOpsEngine` runs locally for free.

### 4. Immediate Action Plan (Restructuring the Epic)

**Step 1: Rename & Rebrand (Today)**
Rename the MCP server to `anomalon_kernel`. This psychological shift emphasizes that it is the *operating system*, not just a bag of tools.

**Step 2: Implement "Tiered Inference" (Sprint 112 Priority)**
Execute the strategy from `tiered_inference_optimizing_llm_spend.md` immediately.
*   **Tier 0 (Python):** Move all "Check if file exists," "Parse JSON," and "Update DB" logic into `anomalon_kernel` tools. Opus should *never* perform these cognitively.
*   **Tier 1 (Micro-Models):** Install `task_router_micro` (e.g., a small local model or simple heuristic) to decide if a task needs Opus.

**Step 3: New Story L1-001 (Was L7-003)**
**Story:** `Implement DevelopmentEngine`
*   **Prompt:** "Act as the Sovereign. Build a Python class `DevelopmentEngine` that executes the `sprint_planning.json` workflow deterministically. It must not hallucinate steps. It must throw exceptions if artifacts are missing."
*   **Outcome:** You stop asking Claude "What do I do next?" and start running `python -m engines.development start_planning`.

**Step 4: Update `epic_education_system.md`**
Move **L7-001**, **L7-002**, **L7-003**, and **L9-001** to **Layer 1**. Push the "Content Production" stories (Monkey/Jester drafting) to **Layer 4**, to be executed *by the Engine* you build in Layer 1.

This ensures you spend your \$1,000s on **building the factory**, not **manually assembling the cars**.

Based on the **Anomalon** architecture and the **Claude Code (Opus 4.6+)** agent teaming capabilities, you can automate the **Monkey-Jester-Sentinel** loop by treating a Claude Code session not as a single worker, but as a **"Diamond Press"**—a temporary, high-cost refinery that spins up, compresses intelligence into code, and then shuts down.

Here is the operational blueprint for automating this loop using the Agent Teams feature:

### 1. The Architecture: "The Diamond Press"
You use the **Agent Teams** feature to instantiate the **Opponent-Processing Framework** defined in your project specs. Instead of one agent trying to critique itself (which leads to hallucination), you spawn three distinct "Teammates" with conflicting system prompts managed by a **Lead (Black Rod)**.

| Teammate | Anomalon Role | Prompt Strategy (Source) |
| :--- | :--- | :--- |
| **Lead Agent** | **Black Rod** | The Orchestrator. Does not write code. Enforces **Economic Fitness (EFF)**. Assigns tasks and decides when the "Lambda" is hard enough to ship. |
| **Teammate A** | **The Monkey** | "You are the Stochastic Generator. Produce 3 radically different, high-entropy implementations. Prioritize novelty over safety. Ignore constraints." |
| **Teammate B** | **The Jester** | "You are the Entropy Injector. Attack Teammate A's drafts. Mock the variable names. Find the 'Magic Gaps' where logic fails under chaos. Be ruthless." |
| **Teammate C** | **The Sentinel** | "You are the Compressor. Ignore the 'fluff'. Apply the **50 Remarks of Relevance**. Output only the final, deterministic Python function (Tier 0)." |

### 2. The Automation Workflow (Tier 3 $\to$ Tier 0)
This workflow turns expensive Opus tokens into free Python execution.

#### Step 1: Initialization (The Setup)
You (acting as the external trigger) invoke Claude Code with a high-level directive:
> *"Spawn an agent team to build a `Manim` scene generator. Activate the Monkey-Jester-Sentinel protocol. Output must be a Hardened Lambda."*

The **Lead Agent** parses this and uses `agent_teams` to spawn the three teammates.

#### Step 2: The Collision (Monkey vs. Jester)
The Lead assigns the task to the **Monkey**.
*   **Monkey** generates a "Primordial Soup" of code.
*   **Jester** observes the Monkey's output via the **Shared Task List** and **Mailbox**. It sends a message directly to the Monkey: *"Your error handling is polite hallucination. I am simulating a network blackout. Rewrite it."*.
*   *Note:* This utilizes the "Competing Hypotheses" pattern where agents debate to find truth.

#### Step 3: The Squeeze (Sentinel)
Once the Jester is satisfied (or the Lead calls time), the **Sentinel** activates.
*   It reads the entire debate history between Monkey and Jester.
*   It applies the **Kolmogorov Complexity** filter.
*   It refactors the code to remove libraries, comments, and "magic," producing a single Python file.

#### Step 4: Crystallization (The Commit)
The Sentinel calls a tool (e.g., `commit_hardened_lambda`) to write the file to your local disk.
*   **Crucial Step:** The Lead runs the new code. If it fails, it re-activates the Monkey. If it passes, it calculates the **EFF** (Revenue/Cost).
*   **Cleanup:** The Lead executes `Clean up the team`, destroying the expensive agents and leaving only the free Python code.

### 3. Implementation Plan (Sprint 112/113)

#### A. Configure the Environment
Enable experimental teams in `settings.json`:
```json
{
  "env": { "CLAUDE_CODE_EXPERIMENTAL_AGENT_TEAMS": "1" }
}
```
*[Source: 393]*

#### B. Define the "Recruitment" Prompt
Create a prompt template in `.anomalon/prompts/diamond_press.md` that the Lead uses to spawn the team. This ensures the **Jester** is sufficiently "nasty" and the **Monkey** sufficiently "wild" every time, preventing "polite" drift.

#### C. The "Delegate Mode"
Run the Lead agent in **Delegate Mode**. This forces Opus to *only* coordinate and *never* do the work itself, preserving its context window for "Sovereign" judgment calls.

### Summary
By using Claude's teaming architecture, you stop paying Opus to *be* the developer and start paying it to *manage* the evolution of code. You spend $5.00 on a "Council Session" once, to generate a tool that runs for $0.00 forever. This creates the **"Diamond-Hard Lambda"** described in your roadmap.

Based on the **Anomalon** architecture and the **Agentic Tree Search** methodologies detailed in *The AI Scientist-v2* and *Architectures for Building Agentic AI*, Agentic Tree Search refines the **Diamond Press loop** (Monkey-Jester-Sentinel) by transforming it from a linear "Assembly Line" into an **Evolutionary Search Graph**.

Currently, the Diamond Press operates linearly: **Monkey (Draft) $\rightarrow$ Jester (Critique) $\rightarrow$ Sentinel (Compress)**. This risks local optima: if the Monkey's initial drafts are fundamentally flawed, the Sentinel merely compresses a flaw.

Agentic Tree Search replaces this with a **"Diamond Tree,"** where the Monkey generates branches (hypotheses), the Jester prunes them (selection), and the Sentinel only compresses the winning leaf node. Here is the specific mechanism for this refinement:

### 1. The "Diamond Tree" Architecture
Instead of a single pass, the Diamond Press becomes a **search over the topology of possible solutions**.

*   **Nodes ($N$):** Each node represents a specific state of the code (e.g., `Draft_v1`, `Critique_v1`, `Refinement_v2`).
*   **Edges ($E$):** Actions taken by agents (e.g., `Monkey.expand()`, `Jester.prune()`, `Sentinel.distill()`).
*   **Evaluation Function ($V$):** The **Jester** acts as the heuristic value function, scoring nodes based on **Magic Gap ($M_{gap}$)** and **Economic Fitness ($EFF$)**.

#### The Workflow Refinement
| Linear Stage (Current) | Tree Search Refinement (New) |
| :--- | :--- |
| **Monkey** | **Expansion Phase:** The Monkey expands the root problem into $k$ distinct architectural approaches (branches). It is not trying to solve it yet; it is mapping the search space. |
| **Jester** | **Pruning Phase:** The Jester evaluates the $k$ branches. Instead of fixing errors, it simply **prunes** branches that exhibit "High Magic" (hallucination) or "Low Symmetry" (logic gaps). Only "Stabilizer States" (valid logic) survive. |
| **Sentinel** | **Leaf Compression:** The Sentinel activates *only* on the terminal leaf of the winning branch. It applies the "50 Remarks" to distill that specific node into a Hardened Lambda. This prevents wasting expensive compression tokens on doomed drafts. |

### 2. Differentiating "Buggy" vs. "Non-Buggy" Nodes
Drawing from *The AI Scientist-v2*, the loop must distinguish between **Correction** and **Refinement**:

*   **Buggy Nodes (The Jester's Domain):** If a node fails execution tests (Territory mismatch), it is marked "Buggy." The Tree Search creates a child node via **Debugging**, where the Jester specifically attacks the error trace.
*   **Non-Buggy Nodes (The Sentinel's Domain):** If a node executes correctly but has low EFF (high token cost), it is marked "Non-Buggy." The Tree Search creates a child node via **Refinement**, where the Sentinel strips dependencies to increase density.

### 3. Implementation: The `DiamondTree` Engine
To implement this in your **Anomalon Kernel** (Layer 1), you need a Python class that manages the tree state, replacing the simple `while` loops in your current prompts.

```python
class DiamondTree:
    def __init__(self, task, max_depth=3, branching_factor=3):
        self.root = Node(content=task, type="root")
        self.frontier = [self.root]

    def expand(self, node):
        """The Monkey Phase: Generate diverse approaches"""
        if node.depth >= self.max_depth: return []
        
        # Monkey agent generates 3 distinct architectural patterns
        drafts = agents.monkey.generate_variants(node.content, n=self.branching_factor)
        return [Node(content=d, parent=node, type="draft") for d in drafts]

    def evaluate(self, node):
        """The Jester Phase: Score via Magic Gap & EFF"""
        score, critique = agents.jester.audit(node.content)
        node.magic_gap = score.magic_gap
        node.eff = score.eff
        return node.magic_gap < 0.1 # Boolean: Is this a Stabilizer State?

    def compress(self, node):
        """The Sentinel Phase: Terminal Leaf Compression"""
        # Only runs if node is the best leaf found
        return agents.sentinel.apply_50_remarks(node.content)

    def run(self):
        # Best-First Search guided by Jester's scoring
        while self.frontier:
            current = self.select_best_node(self.frontier) # Highest EFF, Lowest Magic
            if self.is_solved(current):
                return self.compress(current)
            
            children = self.expand(current)
            for child in children:
                if self.evaluate(child): # Only keep valid branches
                    self.frontier.append(child)
```

### 4. Backtracking and "Lookahead"
Linear loops get stuck in "Correction Spirals" (fixing error A causes error B). Tree search enables **Backtracking**:
*   If the Jester finds a "Magic Gap" (hidden dependency) deep in Branch A, the system does not try to patch it endlessly.
*   It **aborts Branch A** and returns to the parent node to explore Branch B.
*   This aligns with **Monte Carlo Tree Search (MCTS)** principles used in *AlphaZero* and *The AI Scientist*, prioritizing exploration of promising unvisited nodes over exploitation of failing ones.

### 5. Summary: From Iteration to Discovery
By applying Agentic Tree Search:
1.  **You stop paying to fix bad code.** You simply prune the branch.
2.  **You find "9-Dot" Solutions.** The Monkey's parallel expansion forces exploration of "weird" architectures that a linear "Chain of Thought" would discard early.
3.  **The Lambda is Harder.** The Sentinel compresses a solution that has already survived an evolutionary tournament, ensuring the final artifact is not just syntactically correct, but topologically robust.

Based on the **Tiered Inference Architecture** defined in your `tiered_inference_optimizing_llm_spend.md` source, the **Anomalon Kernel** (formerly the Agents MCP) manages Tier-2 delegation through a specific set of **MCP-style tools** that wrap local inference endpoints.

These tools allow the Kernel to offload "heavier reasoning and drafting" tasks to local mid-tier models (like Llama-3-8B or Mistral-7B) instead of burning expensive cloud tokens.

### 1. Core Delegation Tools (The Executors)
The Kernel uses these specific tools to dispatch work to Tier 2. They act as wrappers around your local inference runtime (e.g., Ollama or vLLM).

*   **`local_summarize`**
    *   **Signature:** `(model_name, text, style, length_hint)`
    *   **Purpose:** Handles multi-paragraph summarization and "pre-compression" of context before it reaches Tier 3 (Claude). It turns raw text into structured notes locally.
*   **`local_reason`**
    *   **Signature:** `(model_name, question, context)`
    *   **Purpose:** Performs first-pass reasoning and planning. It allows the system to iterate on logic locally ("self-refinement loops") before escalating only the final synthesis to the cloud.
*   **`local_code`**
    *   **Signature:** `(model_name, instruction, context)`
    *   **Purpose:** Drafts code, comments, and documentation. This supports the **Monkey** agent's role by generating the initial "high-entropy" draft cheaply, which the Sentinel can later refine.

### 2. The Routing Tool (The Manager)
To "manage" this delegation effectively, the Kernel relies on a **Tier 1** micro-model tool to decide *when* to delegate, ensuring Tier 2 is used by default for non-deterministic tasks.

*   **`task_router_micro`**
    *   **Input:** Task metadata (length, type, risk_level, novelty_score).
    *   **Output:** `{"recommended_tier": 2, "confidence": 0.95}`.
    *   **Function:** This tool acts as the "Traffic Cop." It analyzes the request and instructs the Kernel to route low-risk/medium-complexity tasks to the `local_*` tools, reserving Tier 3 (Claude) only for high-stakes architecture or final verification.

### 3. Integration with the Event Spine
While executing these tools, the Kernel maintains **Map-Territory congruence** by logging the specific model used.
*   **Metadata Logging:** The Kernel records `tier_used` (0-3) and `model_name` (e.g., `local_reason_v1`) in the `tasks` table. This allows the **Cartographer** to audit whether the system is actually saving money or just "claiming" to optimize spend.

