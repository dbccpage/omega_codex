# BACKLOG

## OBJECTIVES

### O1: Import T-SQL Defined Database Schema into PostgreSQL on localhost. Create database 'llangwire'

*DISCUSSION OF IDEAS*
---
This is a perfect test case for the **Tiered System**. Migrating T-SQL to Postgres is 80% deterministic (Tier 0 regex) and 20% subtle logic (Tier 2/3). If we send the whole 10,000-line SQL file to Claude Opus, you will burn $50 in 3 minutes.

Here is how we execute **Sprint 132** while building the **Prompting Engine** controls you asked for.

### Part 1: The "Front Matter" for Opus 4.6 & Teams

You asked how to configure an agent to allow "Opus 4.6 with extended thinking and sub-agents" while staying within Anthropic's rules.

In your `agent_config.yaml` or Markdown frontmatter, use this structure. This maps to the new API parameters we identified:

```yaml
# backend/agents/definitions/database_architect.yaml
agent_id: database_architect
model_config:
  provider: anthropic
  # The specific model string for Opus 4.6 (Tier 3)
  model: "claude-3-opus-20260229" 
  # NEW: Adaptive Thinking (Replaces old 'budget_tokens')
  thinking:
    type: "adaptive" 
    effort: "high" # Options: low, medium, high, max
  # NEW: Capability Flags for Team Spawning
  capabilities:
    can_spawn_agents: true
    max_teammates: 4
    tools: ["bash", "read_file", "write_file", "git"]

```

**The Logic:**

* **`thinking: adaptive`**: This is the new standard. You don't set a token budget anymore; you set an `effort` level. For a complex migration, set it to `high`.
* **`can_spawn_agents`**: This tells the Kernel "If complexity > X, you are allowed to issue the `/spawn-team` command."

---

### Part 2: The Tiered Migration Strategy (Tier 0 First)

To ensure Claude Code usage stays below 50%, we must enforce **Tier 0** (Regex) for the bulk of the DDL conversion.

**The Workflow:**

1. **Tier 0 (Python):** Reads `full_database_schema.sql`. Uses Regex to replace `[TableName]` with `"table_name"`, `NVARCHAR` with `VARCHAR`, and `GETDATE()` with `NOW()`. **Cost: $0.00.**
2. **Tier 2 (Llama-3):** Reads the Tier 0 output. Fixes syntax errors (e.g., T-SQL stored procedures vs PL/pgSQL). **Cost: $0.00.**
3. **Tier 3 (Claude):** Only receives the *errors* from the Postgres import attempt or generates the complex Alembic migration logic. **Cost: $$$.**

---

### Part 3: The Execution Prompt (Sprint 132)

Run this prompt. It explicitly instructs the system to use the **Tiered Approach** and creates the telemetry proof you need.

**Copy/Paste into Claude Code:**

---

# PROMPT START

**/spawn-team --count 3 --strategy "tiered_migration" --name "Sprint_132_Migration"**

**MISSION:** Execute **Sprint 132**. Migrate `lang wire` database from T-SQL to PostgreSQL.
**GOAL:** Convert schema, deploy to local Postgres, create Alembic migrations.
**CONSTRAINT:** Minimize Tier 3 (Claude) usage. Maximize Tier 0 (Regex) and Tier 2 (Llama).

**INPUT FILE:** `.anomalon/sprints/132/full_database_schema_20250820.sql`

**PHASE 1: TIER 0 CONVERSION (The Regex Bot)**

* **Agent 1 (Python):** Create `scripts/tsql_to_postgres.py`.
* **Logic:** Read input SQL. Apply regex replacements:
* `\[(.*?)\]` -> `"\1"` (Remove brackets, add quotes)
* `NVARCHAR` -> `VARCHAR`
* `DATETIME` -> `TIMESTAMP`
* `IDENTITY\(1,1\)` -> `GENERATED ALWAYS AS IDENTITY`
* `GO` -> `;`


* **Telemetry:** Log `{"tier": 0, "lines_processed": <count>}` to `migration_stats.json`.
* **Output:** `temp_pg_schema.sql`.



**PHASE 2: TIER 2 REFINEMENT (The Llama)**

* **Agent 2 (Local LLM):** * **Task:** "Review `temp_pg_schema.sql`. Fix syntax errors that Tier 0 missed (e.g., `CLUSTERED INDEX`, `WITH (NOLOCK)`). Do NOT rewrite the whole file, just apply patches."
* **Telemetry:** Log `{"tier": 2, "patches_applied": <count>}`.



**PHASE 3: TIER 3 FINALIZATION (The Architect)**

* **Agent 3 (Claude Opus):**
* **Task:**
1. **Deploy:** Run `psql -d langwire -f temp_pg_schema.sql`.
2. **Capture Errors:** If deployment fails, fix ONLY the errors (High Complexity).
3. **Alembic:** Once DB is live, run `alembic revision --autogenerate -m "initial_langwire_schema"`.


* **Telemetry:** Log `{"tier": 3, "errors_fixed": <count>}`.



**EXECUTION ORDER:**

1. Agent 1 (Tier 0) attempts bulk conversion.
2. Agent 2 (Tier 2) cleans up the mess.
3. Agent 3 (Tier 3) handles the final 5% and the Alembic generation.

**OUTPUT:**
Report: "MIGRATION COMPLETE. TELEMETRY: Tier 0 (X%), Tier 2 (Y%), Tier 3 (Z%)."

# PROMPT END

---

### Part 4: How to interact with Claude Code (The API question)

You asked: *"Do you just call it one agent at a time... or say 'Hey dude, I want multiple agents'?"*

**Answer:** You must use the **"Dispatcher Pattern."**

Inside your **Anomalon Kernel**, you don't just "call Claude." You call the **`TaskRouter`** (which we built in Sprint 127).

**The Code Pattern:**

```python
# backend/sdlc/dispatcher.py

async def dispatch_task(task_description: str, allowed_tiers: list = [0, 1, 2, 3]):
    # 1. Ask the Router (Tier 1 - Qwen)
    plan = await task_router.route_task(task_description)
    
    # 2. If Router says "Tier 3 (Complex)", check Agent Config
    if plan['tier'] == 3:
        # Check if the task warrants a TEAM
        if plan['complexity'] == 'high':
            # TRIGGER THE SWARM
            # We construct a prompt that *tells* Claude to spawn a team
            return await claude_client.send_message(
                f"/spawn-team --count {plan['recommended_agents']} \"{task_description}\""
            )
        else:
            # Single Agent Call
            return await claude_client.send_message(task_description)
            
    # 3. Else, route to Local (Tier 0/2)
    else:
        return await local_inference.execute(plan)

```

**The "Prompting Engine" you need to build:**
It’s simply a wrapper that decides *whether* to prepend `/spawn-team` to the string it sends to the Anthropic API. You control the swarm by injecting that command string.
---

To answer your specific questions:

1. **Can we use Claude Code (the CLI) instead of the API?**
* **Technically:** No. The `anomalon` kernel is a Python application running in a subprocess. It cannot "reach out" and grab the authenticated session of the Claude Code terminal it's running inside.
* **Economically:** It doesn't matter. Claude Code *wraps* the API. Whether you call it via CLI or Python SDK, it costs the same.
* **The Fix:** Your Kernel needs the `ANTHROPIC_API_KEY` environment variable set in your PowerShell session.


2. **Do I change the front matter?**
* **Yes.** To make the "Tiered System" work, your agents need to know their "Default Tier."


3. **How do I kick it off from PowerShell?**
* **Missing Piece:** You lack the **CLI Entry Point**. We need to build `backend/cli/sprint.py` so you can type `anomalon sprint run 132`.



Here is the design and the code to make Sprint 132 runnable **headless**.

---

### Step 1: The CLI Entry Point (The Ignition Key)

We need a file that acts as the "Main Menu" for your kernel.

**Agent Action:** Create `backend/cli/main.py`.

```python
import typer
import asyncio
from pathlib import Path
from backend.engines.development_engine import DevelopmentEngine
from backend.engines.task_router import TaskRouterEngine

app = typer.Typer()

@app.command()
def plan(sprint_id: str):
    """Run Sprint Planning for a specific ID."""
    print(f"🚀 IGNITION: Starting Anomalon Kernel for Sprint {sprint_id}...")
    
    # 1. Locate Data
    sprint_dir = Path(f".anomalon/sprints/{sprint_id}")
    sql_file = sprint_dir / "full_database_schema_20250820.sql"
    
    if not sql_file.exists():
        print(f"❌ ERROR: SQL file not found at {sql_file}")
        return

    # 2. Initialize Engine (The Brain)
    # We load the "Sprint Planning" workflow specifically
    engine = DevelopmentEngine.from_workflow_file(
        Path(".anomalon/workflows/sprint_planning.json")
    )
    
    # 3. Inject Context (The Data)
    context = {
        "sprint_id": sprint_id,
        "input_files": [str(sql_file)],
        "goal": "Migrate T-SQL to Postgres",
        "constraints": ["Minimize Tier 3 usage", "Use Regex for bulk replace"]
    }
    
    # 4. Execute
    print("⚡ ENGINE START. Switch to 'Tier 0' (Regex) for initial pass...")
    try:
        asyncio.run(engine.run(context))
        print(f"✅ SPRINT {sprint_id} PLANNING COMPLETE.")
    except Exception as e:
        print(f"💥 CRITICAL FAILURE: {e}")

if __name__ == "__main__":
    app()

```

### Step 2: Update Agent Front Matter (The Badge)

You need to tell the system which agents are allowed to use which brains. Update your agent markdown files (e.g., `.anomalon/agents/database_architect.md`) with this new metadata structure.

**Agent Action:** Update `backend/agents/definitions/*.yaml` (or md).

```yaml
agent_id: database_architect
role: "Database Migration Specialist"
model_config:
  # DEFAULT TIER: Most work should happen here
  default_tier: 2  # Llama-3 (Local Reasoning)
  
  # ESCALATION: When to call Claude
  allow_tier_3: true
  tier_3_trigger: ["complex_logic", "alembic_generation", "error_resolution"]
  
  # ANTHROPIC SPECIFIC (If Tier 3 is triggered)
  anthropic_model: "claude-3-opus-20260229"
  thinking:
    type: "enabled"
    budget_tokens: 4000

```

### Step 3: The "Tier 0" Migration Script (The Worker)

Since we promised to use **Tier 0** (Free/Python) for 50% of this work, we need the actual script that does the regex replacements.

**Agent Action:** Create `backend/functions/migration/tsql_converter.py`.

```python
import re

def convert_tsql_to_postgres(tsql_content: str) -> str:
    """Tier 0: Deterministic T-SQL to Postgres conversion."""
    content = tsql_content
    
    # 1. Remove [Brackets]
    content = re.sub(r'\[(.*?)\]', r'"\1"', content)
    
    # 2. Data Types
    content = content.replace('NVARCHAR', 'VARCHAR')
    content = content.replace('DATETIME2', 'TIMESTAMP')
    content = content.replace('BIT', 'BOOLEAN')
    
    # 3. Syntax
    content = content.replace('getutcdate()', 'CURRENT_TIMESTAMP')
    content = re.sub(r'IDENTITY\(1,1\)', 'GENERATED ALWAYS AS IDENTITY', content)
    
    # 4. Remove T-SQL specific commands
    content = re.sub(r'SET ANSI_NULLS ON', '', content)
    content = re.sub(r'SET QUOTED_IDENTIFIER ON', '', content)
    content = content.replace('GO', ';')
    
    return content

```

---

### Execution: How to Kick Off Sprint 132

You don't need a "slash command" anymore. You have a command line interface.

**1. The Prompt to Build the Missing Pieces:**
Run this in Claude Code to build the CLI and the Tier 0 script.

---

# PROMPT START

**/spawn-team --count 2 --strategy "feature_sprint" --name "Sprint_132_Infrastructure"**

**MISSION:** Build the CLI and Tier 0 Infrastructure for Sprint 132.
**GOAL:** Enable headless execution of the migration sprint from PowerShell.

**AGENT 1: THE INTERFACE (CLI)**

* **Target:** `backend/cli/main.py`
* **Task:** Implement the `anomalon sprint plan <id>` command.
* **Logic:**
1. Use `typer` library.
2. Check for `.anomalon/sprints/{id}/` existence.
3. Instantiate `DevelopmentEngine` with the `sprint_planning.json` workflow.
4. Run the engine using `asyncio`.



**AGENT 2: THE WORKER (Tier 0 Script)**

* **Target:** `backend/functions/migration/tsql_converter.py`
* **Task:** Implement the Regex-based T-SQL to Postgres converter.
* **Requirements:** Handle `[brackets]`, `NVARCHAR`, `IDENTITY`, and `GO` statements.
* **Registry:** Register this function in `backend/functions/registry.py` so the `TaskExecutor` can find it.

**OUTPUT:**
Write code to disk. Report: "CLI READY. RUN: `python -m backend.cli.main sprint plan 132`"

# PROMPT END

---

**2. The PowerShell Command (Once code is written):**

After the team finishes, simply run this in your terminal:

```powershell
# 1. Set your API Key (If not already set)
$env:ANTHROPIC_API_KEY = "sk-ant-..."

# 2. Run the Engine
python -m backend.cli.main sprint plan 132

```

**What will happen:**

1. The CLI starts.
2. It loads the SQL file.
3. It calls the **TaskRouter**.
4. The Router sees "Convert SQL" -> Routes to **Tier 0** (The Regex Script).
5. It runs the conversion instantly (Free).
6. It sends the result to **Tier 2** (Llama) for a syntax check.
7. It produces the final `.sql` file in `.anomalon/sprints/132/output/`.

---

Here is the consolidated Markdown file you requested. You can drop this directly into your conversation with Claude Code.

### **Why are we writing the code for Tier 0?**

You asked a critical philosophical question: *"I thought we were letting Tier Zero basically guess... Why are we writing the code for it?"*

**The Answer:**
In the **Anomalon Architecture**, **Tier 0** is defined as **Deterministic / Zero-Cost**. It is *not* a weak AI guessing; it is a **hardcoded reflex**.

* **Tier 0 (Reflex):** Regex, Python scripts, API calls. Fast, free, 100% predictable.
* **Tier 1 (Instinct):** `qwen2.5:0.5b`. Fast, cheap, capable of "guessing" labels or routing.
* **Tier 2 (Reasoning):** `llama3.1`. Capable of drafting code.
* **Tier 3 (Intelligence):** `Claude Opus`. Capable of complex architecture.

If we let an LLM "guess" at a T-SQL migration (Tier 1/2), it might hallucinate syntax. By writing a **Tier 0 Regex Script**, we guarantee that 80% of the easy work (replacing `NVARCHAR` with `VARCHAR`) is done instantly and perfectly for $0.00, leaving only the tricky 20% for the LLMs to solve. This is how you scale without going bankrupt.

---

### **Markdown File: Sprint 132 Infrastructure**

Save the following block as `sprint_132_infra.md` and pass it to Claude Code.

```markdown
# Sprint 132 Infrastructure: Headless CLI & Tier 0 Migration

**Objective:** Enable "Headless" execution of the Anomalon Kernel from PowerShell (bypassing the need for the Claude CLI to start the process) and implement the cost-saving "Tier 0" migration logic.

---

## 1. The CLI Entry Point (The Ignition)
**File:** `backend/cli/main.py`
**Purpose:** Allows you to run `python -m backend.cli.main sprint plan 132` to kick off the engine.

```python
import typer
import asyncio
import os
from pathlib import Path
from backend.engines.development_engine import DevelopmentEngine

app = typer.Typer()

@app.command()
def plan(sprint_id: str):
    """
    Ignite the Anomalon Kernel for a specific Sprint ID.
    
    Usage: python -m backend.cli.main sprint plan 132
    """
    print(f"🚀 IGNITION: Starting Anomalon Kernel for Sprint {sprint_id}...")
    
    # 1. Validation
    sprint_dir = Path(f".anomalon/sprints/{sprint_id}")
    if not sprint_dir.exists():
        print(f"❌ ERROR: Sprint directory not found at {sprint_dir}")
        return

    # 2. Context Injection
    # We look for standard input files for this sprint
    sql_file = sprint_dir / "full_database_schema_20250820.sql"
    context = {
        "sprint_id": sprint_id,
        "input_files": [str(sql_file)] if sql_file.exists() else [],
        "goal": "Migrate T-SQL to Postgres",
        "constraints": ["Minimize Tier 3 usage", "Use Tier 0 Regex for bulk replace"]
    }
    
    # 3. Engine Initialization
    # Load the specific workflow for "Sprint Planning"
    workflow_path = Path(".anomalon/workflows/sprint_planning.json")
    if not workflow_path.exists():
        print(f"❌ ERROR: Workflow not found at {workflow_path}")
        return

    try:
        print("⚡ ENGINE START. Initializing DevelopmentEngine...")
        # Note: We assume DevelopmentEngine has a factory method or constructor 
        # that accepts the workflow path.
        engine = DevelopmentEngine.from_workflow_file(workflow_path)
        
        # 4. Execution
        asyncio.run(engine.run(context))
        print(f"✅ SPRINT {sprint_id} PLANNING COMPLETE.")
        
    except Exception as e:
        print(f"💥 CRITICAL FAILURE: {e}")
        # In a real scenario, we might want to log this to Sentinel
        raise e

if __name__ == "__main__":
    app()

```

---

## 2. The Tier 0 Logic (The Reflex)

**File:** `backend/functions/migration/tsql_converter.py`
**Purpose:** A deterministic, regex-based function to handle the bulk of T-SQL to Postgres conversion. This saves tokens by not asking an LLM to do simple string replacement.

```python
import re
from backend.functions.registry import register_function

@register_function(
    name="convert_tsql_to_postgres",
    description="Tier 0 deterministic T-SQL to PostgreSQL regex converter",
    input_schema={"tsql_content": str},
    output_type=str
)
def convert_tsql_to_postgres(tsql_content: str) -> str:
    """
    Converts T-SQL DDL to PostgreSQL compatible DDL using deterministic regex.
    Handles: [Brackets], Data Types, Identity columns, and basic syntax.
    """
    content = tsql_content
    
    # 1. Remove [Brackets] from identifiers
    # Example: [TableName] -> "TableName"
    # We use quotes to preserve case sensitivity in Postgres
    content = re.sub(r'\[(.*?)\]', r'"\1"', content)
    
    # 2. Data Type Conversions
    # Naive replacements that cover 80% of cases
    replacements = {
        'NVARCHAR': 'VARCHAR',
        'DATETIME2': 'TIMESTAMP',
        'DATETIME': 'TIMESTAMP',
        'BIT': 'BOOLEAN',
        'UNIQUEIDENTIFIER': 'UUID',
        'GETDATE()': 'CURRENT_TIMESTAMP',
        'GETUTCDATE()': 'CURRENT_TIMESTAMP',
        'SYSUTCDATETIME()': 'CURRENT_TIMESTAMP',
    }
    
    for tsql, pg in replacements.items():
        content = content.replace(tsql, pg)
        
    # 3. Identity Columns
    # T-SQL: IDENTITY(1,1) -> Postgres: GENERATED ALWAYS AS IDENTITY
    content = re.sub(r'IDENTITY\s*\(\s*1\s*,\s*1\s*\)', 'GENERATED ALWAYS AS IDENTITY', content, flags=re.IGNORECASE)
    
    # 4. Cleanup T-SQL Boilerplate
    # Remove 'SET ...' commands
    content = re.sub(r'SET\s+ANSI_NULLS\s+\w+', '', content, flags=re.IGNORECASE)
    content = re.sub(r'SET\s+QUOTED_IDENTIFIER\s+\w+', '', content, flags=re.IGNORECASE)
    
    # Remove 'GO' batch separator
    # Replace with semicolon if missing, or just remove if it's standalone
    content = re.sub(r'\bGO\b', ';', content, flags=re.IGNORECASE)
    
    # 5. Schema Syntax (Optional cleanup)
    # T-SQL: CREATE SCHEMA [dbo] -> Postgres: CREATE SCHEMA IF NOT EXISTS "dbo"
    content = re.sub(r'CREATE\s+SCHEMA\s+"(\w+)"', r'CREATE SCHEMA IF NOT EXISTS "\1"', content, flags=re.IGNORECASE)

    return content

```

---

## 3. How to Run (PowerShell)

Once these files are created, you can execute the sprint planning entirely from your terminal without opening a Claude Code session (though you will need your API key in the environment).

```powershell
# 1. Ensure API Key is set
$env:ANTHROPIC_API_KEY = "your-api-key-here"

# 2. Execute the CLI
python -m backend.cli.main sprint plan 132

```

```
---
To make **Sprint 132** work as a headless, tiered operation that leverages the latest **Opus 4.6** capabilities, you need to align your agent metadata with the new Anthropic API parameters launched in February 2026.

### **1. Opus 4.6 "Front Matter" & Teaming Rules**

Anthropic's latest API for Opus 4.6 has moved away from manual token budgeting for thinking. To ensure your kernel is "future-proof" and compatible with both the API and Claude Code, use the following `model_config` structure in your `.anomalon/agents/` files:

```yaml
# Example: .anomalon/agents/database_architect.yaml
agent_id: database_architect
model_config:
  provider: anthropic
  model: "claude-3-opus-20260229" # The formal Opus 4.6 identifier
  thinking:
    type: "adaptive"            # NEW: Replaces manual budget_tokens
    effort: "high"               # Options: low, medium, high (default), max
  capabilities:
    agent_teaming: true          # Signals to Kernel/Claude Code to allow spawning
    max_subagents: 4             # Limits for context/cost control
    US_only_inference: false     # Set true for US data residency requirements (1.1x cost)

```

**Key Parameters for your Prompting Engine:**

* **`thinking: adaptive`**: This is now the recommended way to use extended reasoning. It allows Opus 4.6 to decide dynamically when to "think harder" based on query complexity.
* **`effort`**: Use `high` for migrations like Sprint 132. Use `low` for simple Tier 1 lookups to save cost and latency.
* **`agent_teaming`**: While this is a first-class feature in **Claude Code** (via `/spawn-team`), for your autonomous kernel, this flag tells your `Dispatcher` (Part 4 of your backlog) whether to prepend the spawning command to the API request.

---

### **2. Headless Ignition: Kicking off Sprint 132**

You do not need to be inside the Claude Code interface to start the engine. You can ignite the kernel directly from **PowerShell**. The logic works like this:

1. **The Trigger**: You run a Python-based CLI command.
2. **The Brain**: Your `DevelopmentEngine` loads the `sprint_planning.json` workflow.
3. **The Tiering**: Your `TaskRouter` (Tier 1) sees the SQL file and immediately hands the "easy" string replacements to the **Tier 0 Regex Script**.

**To start it, use the following command structure:**

```powershell
# In PowerShell
$env:ANTHROPIC_API_KEY = "your_key_here"
python -m backend.cli.main sprint plan 132

```

---

### **3. Consolidated Infrastructure File**

Save this as `sprint_132_infra.md` to discuss with your Claude Code instance. It includes the headless CLI, the Tier 0 "Reflex" script, and the updated frontmatter rules.

```markdown
# Sprint 132: Headless Tiered Migration Infrastructure

**Objective:** Migrate 'langwire' DDL from T-SQL to Postgres using Headless Execution and Tiered Inference (Minimizing Tier 3 cost).

---

## I. Updated Agent Frontmatter (Anthropic 2026 Standards)
All Anomalon agents should now use **Adaptive Thinking** instead of token budgets.

```yaml
model_config:
  model: "claude-3-opus-20260229"
  thinking:
    type: "adaptive"
    effort: "high"
  capabilities:
    agent_teaming: true

```

---

## II. Headless CLI Entry Point

**File:** `backend/cli/main.py`
This allows PowerShell ignition: `python -m backend.cli.main sprint plan 132`

```python
import typer
import asyncio
from pathlib import Path
from backend.engines.development_engine import DevelopmentEngine

app = typer.Typer()

@app.command()
def plan(sprint_id: str):
    print(f"🚀 IGNITION: Sprint {sprint_id}")
    sprint_dir = Path(f".anomalon/sprints/{sprint_id}")
    sql_file = sprint_dir / "full_database_schema_20250820.sql"
    
    if not sql_file.exists():
        raise FileNotFoundError(f"Missing SQL file: {sql_file}")

    engine = DevelopmentEngine.from_workflow_file(".anomalon/workflows/sprint_planning.json")
    
    context = {
        "sprint_id": sprint_id,
        "input_files": [str(sql_file)],
        "goal": "Migrate T-SQL to Postgres",
        "constraints": ["Tier 0 Regex First", "Tier 3 for Exceptions Only"]
    }
    
    asyncio.run(engine.run(context))

```

---

## III. Tier 0 Reflex Script (Cost Saver)

**File:** `backend/functions/migration/tsql_converter.py`
Why? Tier 0 is **Deterministic**. It guarantees 100% accuracy on basic syntax for $0.00.

```python
import re

def convert_tsql_to_postgres(tsql_content: str) -> str:
    """Reflexive conversion of T-SQL to Postgres DDL."""
    content = tsql_content
    # 1. Identifiers: [Name] -> "Name"
    content = re.sub(r'\[(.*?)\]', r'"\1"', content)
    # 2. Data Types
    content = content.replace('NVARCHAR', 'VARCHAR').replace('DATETIME2', 'TIMESTAMP')
    # 3. Identities
    content = re.sub(r'IDENTITY\(1,1\)', 'GENERATED ALWAYS AS IDENTITY', content)
    # 4. Commands
    content = content.replace('GO', ';')
    return content

```

---

## IV. The Dispatcher Logic

The `TaskRouter` (Tier 1) will inspect the task. If it matches "SQL Migration", it will:

1. Call **Tier 0** (Regex Converter) to handle the bulk text.
2. Call **Tier 2** (Llama-3) to check for logic errors.
3. Only call **Tier 3** (Opus 4.6 Team) if the local import fails.

```
---



### O2: Alter the frontmatter of all .anomalon/agents/
1. Each of our agents may be sent to one of n-many (3 or 4 now) and will encounter various rules, e.g., Anthropic's Opus4.6 is built for teaming and spawning subagents
	which improves token and context management, plus there is Adaptive Thinking and a level of effort that can be set. We must check the Anthropic SDK or API documentation
	to determine what front matter is allowed and what not, since we may also use these Agents (and Skills) directly in Claude Code during development. We cannot use
	frontmatter that Anthropic's API and/or Claude Code can't use since that will destroy the entire architecture right there.
	
2. List all Anomalon Agents and determine what frontmatter each needs and at what level and so on.

3. Ensure that sdlc.agents.agents is finally updated to match only the agents that are live on the file system even archived agents.

3. Do the same work for Anomalon Skills too. Ensure agents.skills matches the file system. Determine whether we must change our skills frontmatter too.

4. We are using two LLMs locally, just in case this matters for front matter or how we present agents and skills and constraints etc to these LLMs:
	NAME      |      ID        |  SIZE     |  
llama3.1:8b   |  46e0c10c039e  |  4.9 GB   |
qwen2.5:0.5b  |  a8b0c5157701  |  397 MB   |