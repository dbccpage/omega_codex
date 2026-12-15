--- yaml
title: agents_readme
file_name: README.md
file_location: ~/anomalon/anomalon_kernel/application/agents/README.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Agents MCP Server (Anomalon Kernel Orchestration)

Exposes the SDLC agent hierarchy and workflow orchestration to Claude Code via MCP. This package is the **MCP driving adapter**; core logic is migrating to **anomalon_kernel** (Hexagonal Architecture). See `anomalon_kernel/README.md` and `.anomalon/canonical_documents/kernel_transition_migration.md` for the transition plan.

## Tools

| Tool | Description |
|------|-------------|
| `find_expert` | Search for agents by topic (e.g., "postgresql performance") |
| `get_agent_prompt` | Get full prompt for an agent, with level/specialty injection |
| `get_agent_skills` | Get skill profile for an agent (proficiencies, usage stats) |
| `list_agents` | List all agents, optionally filtered by level or team |
| `record_agent_result` | Log work done as an agent to `invocation_results.jsonl` |
| `submit_evaluation_start` | Submit BLOB1 predictions (v6.2 schema) |
| `submit_evaluation_end` | Submit BLOB2 actuals and compute Brier score |

## Evaluation System (BLOB Protocol v6.2)

The ACTUAL evaluation system uses `agents.evaluations_sprints` table (not `sprints.agent_activity`).

### BLOB1 - Evaluation START

```python
mcp__agents__submit_evaluation_start(
    start_client_request_id="<uuid>",  # Idempotency key
    sprint_id=27,                       # Integer sprint number
    agent_code="blackrod",
    task_code="SPRINT-027-PLANNING",
    predictions={"p_success": 0.75}     # Required: p_success [0,1]
)
# Returns: evaluation_id, start_hash
```

### BLOB2 - Evaluation END

```python
mcp__agents__submit_evaluation_end(
    end_client_request_id="<uuid>",
    start_client_request_id="<uuid>",   # Links to BLOB1
    agent_code="blackrod",
    actuals={"actual": 1},              # Required: 0 or 1
    outcome={"status": "complete"}
)
# Returns: brier_score = (p_success - actual)^2
```

## Consolidated Agents

SADC agents are consolidated into two types per team:

- `*_dev` - Development agents with dynamic level (architect, developer, apprentice)
- `*_sme` - Subject matter experts with dynamic specialty

### Using get_agent_prompt

```json
// Get developer-level AI/ML agent
{"agent_name": "aiml_dev", "level": "developer"}

// Get architect-level database agent
{"agent_name": "database_dev", "level": "architect"}

// Get PyTorch specialist
{"agent_name": "aiml_sme", "specialty": "pytorch"}

// Get FastAPI specialist
{"agent_name": "developers_sme", "specialty": "fastapi"}
```

### Available Levels (for *_dev agents)

| Level | Role | Confidence |
|-------|------|------------|
| `architect` | Expert designer | High - catches errors, reviews patterns |
| `developer` | Practitioner | Medium - implements features, follows patterns |
| `apprentice` | Questioner | Developing - challenges assumptions, asks questions |

### SADC Teams

| Team | Dev Agent | SME Agent | Specialties |
|------|-----------|-----------|-------------|
| aiml | `aiml_dev` | `aiml_sme` | mlflow, pytorch, transformers, vector_db |
| database | `database_dev` | `database_sme` | postgres_*, sqlserver_* |
| developers | `developers_dev` | `developers_sme` | fastapi, react, typescript, etc. |
| devops | `devops_dev` | `devops_sme` | builds, deployments, git, logging |
| qa | `qa_dev` | `qa_sme` | api_testing, load_testing, playwright |
| security | `security_dev` | `security_sme` | owasp, penetration_testing, sast_dast |
| releases | `releases_dev` | `releases_sme` | changelog, semantic_versioning |

## Setup

1. Install dependencies:

   ```bash
   pip install -r requirements.txt
   ```

2. Add to Claude Code config (`~/.claude/claude_desktop_config.json` or project `.mcp.json`):

   ```json
   {
     "mcpServers": {
       "agents": {
         "command": "python",
         "args": ["-m", "anomalon_kernel.agents_mcp.server"],
         "cwd": "/path/to/anomalon"
       }
     }
   }
   ```

3. Restart Claude Code

## Logging (workflow / worker)

Workflow and worker logs do **not** write to files. They go to:

- **Console** – always (structlog `ConsoleRenderer`).
- **Seq** – when `SEQ_SERVER_URL` is set in `.env` (optional; CLEF ingest). Use this to see what’s happening when you run a workflow.

Do not add file handlers for workflow/worker logs; use Seq (or console) for visibility.

## Usage Examples

```
Claude: [calls find_expert with topic="postgresql slow query"]
→ Returns: sme_postgres_performance_tuning, architect_postgres_dev, etc.

Claude: [calls get_agent_prompt with agent_name="sme_postgres_performance_tuning"]
→ Returns: Full agent prompt with expertise, constraints, output format

Claude: [does the work following agent instructions]

Claude: [calls record_agent_result with status, summary, files_modified]
→ Logs to .anomalon/agents/invocation_results.jsonl
```

## Results File

Simple invocation results are logged to `.anomalon/agents/invocation_results.jsonl`:

```json
{"timestamp": "2025-01-02T...", "agent_name": "sme_postgres_performance_tuning", "task": "Optimize slow query", "result": {"status": "complete", "summary": "Added index on...", "files_modified": ["migrations/001.sql"]}}
```

## Database Tables

The MCP server uses the `sdlc` database with the following tables:

### agents schema (PRIMARY)

| Table | Purpose |
|-------|---------|
| `agents.agents` | Agent definitions and metadata |
| `agents.evaluations_sprints` | BLOB1/BLOB2 evaluation records |
| `agents.skills` | Skill assignments to agents |
| `agents.skill_definitions_v2` | Skill metadata (Sprint 030 schema) |
| `agents.workflow_*` | Workflow engine tables |

### sprints schema (LIMITED)

| Table | Purpose |
|-------|---------|
| `sprints.sprints` | Sprint metadata (EXISTS) |
| `sprints.agent_evaluations` | Legacy evaluations (rarely used) |

> **WARNING**: Many models in `backend/sprints/models.py` reference phantom tables
> that do not exist (agent_activity, sprint_tasks, etc.). Do not use these models.

## Graphiti Knowledge Graph Integration (Sprint 041)

Optional integration with [Graphiti](https://github.com/getzep/graphiti) for semantic storage and retrieval of agent evaluations.

### Features

- **Automatic BLOB Sync**: BLOB1/BLOB2 evaluations are synced to Neo4j as episodes
- **Semantic Search**: Query evaluation history using natural language
- **Entity Extraction**: Agents, sprints, and tasks are automatically extracted as graph entities

### Environment Variables

| Variable | Default | Description |
|----------|---------|-------------|
| `GRAPHITI_ENABLED` | `false` | Enable Graphiti integration |
| `GRAPHITI_URI` | `neo4j://127.0.0.1:7687` | Neo4j connection URI |
| `GRAPHITI_USER` | `neo4j` | Neo4j username |
| `GRAPHITI_PASSWORD` | (required) | Neo4j password |
| `GRAPHITI_GROUP_ID` | `agents-mcp` | Group ID for isolating data |
| `GRAPHITI_SYNC_BLOB` | `true` | Sync BLOB evaluations to Graphiti |
| `GRAPHITI_SYNC_RESULTS` | `false` | Sync agent results to Graphiti |
| `OPENAI_API_KEY` | (required) | For embeddings (text-embedding-3-small) |

### Neo4j Setup

1. Install Neo4j 5.26+ (Desktop, Docker, or Aura):

   ```bash
   # Docker option
   docker run -d --name neo4j \
     -p 7474:7474 -p 7687:7687 \
     -e NEO4J_AUTH=neo4j/your_password \
     neo4j:5.26
   ```

2. Install graphiti-core:

   ```bash
   pip install graphiti-core
   ```

3. Set environment variables:

   ```bash
   export GRAPHITI_ENABLED=true
   export GRAPHITI_PASSWORD=your_password
   export OPENAI_API_KEY=sk-...
   ```

### Query Tools

| Tool | Description |
|------|-------------|
| `search_agent_knowledge` | Semantic search for facts about agents, sprints, tasks |
| `get_agent_history` | Temporal history of agent evaluations |

#### search_agent_knowledge

```python
mcp__agents__search_agent_knowledge(
    query="What tasks has blackrod completed?",
    agent_filter="blackrod",  # Optional
    limit=10
)
```

#### get_agent_history

```python
mcp__agents__get_agent_history(
    agent_code="blackrod",
    sprint_filter=41,  # Optional
    limit=20
)
```

### Troubleshooting

| Issue | Solution |
|-------|----------|
| "Graphiti not enabled" | Set `GRAPHITI_ENABLED=true` |
| "graphiti-core not available" | Run `pip install graphiti-core` |
| "Failed to connect" | Verify Neo4j is running at `GRAPHITI_URI` |
| Empty search results | Sync needs time to build graph; check Neo4j Browser |

### Viewing the Graph

Open Neo4j Browser at http://localhost:7474 and run:

```cypher
MATCH (n) WHERE n.group_id = 'agents-mcp' RETURN n LIMIT 50
```

### Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│  BLOB Protocol v6.2                                              │
│  submit_evaluation_start() → BLOB1 → PostgreSQL + Graphiti      │
│  submit_evaluation_end()   → BLOB2 → PostgreSQL + Graphiti      │
├─────────────────────────────────────────────────────────────────┤
│  PostgreSQL (primary)        │  Neo4j (supplementary)           │
│  agents.evaluations_sprints  │  Episodes, Entities, Facts       │
│  Source of truth             │  Semantic search layer           │
└─────────────────────────────────────────────────────────────────┘
```

Data flow is **fire-and-forget**: Graphiti sync does not block the primary PostgreSQL write. Failures are logged but don't affect BLOB storage.
