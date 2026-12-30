# MEMORY. CONTEXT, AND KNOWLEDGE GRAPHS

Based on the sources provided, it appears you are combining two distinct architectural patterns for agentic memory: the **Confucius SDK's** scaffolding for software engineering agents and **Graphiti** (likely the intended term for "Graffiti") powered by **Neo4j** for temporal knowledge graphs.

Here is an analysis of how these components function and interact within your specified stack:

## 1. The Correction: Graphiti vs. Graffiti

You likely mean **Graphiti**, not "Graffiti." The sources describe **Graphiti** as a framework specifically designed for building "temporally-aware knowledge graphs" that use **Neo4j** as a backend database. Graphiti is the core engine behind Zep’s memory layer, designed to handle dynamic data where relationships and facts evolve over time, which distinguishes it from static RAG approaches.

## 2. Confucius SDK: The Agent Scaffolding

The **Confucius SDK** provides the orchestration layer for your agent. In this specific architecture, it manages the **Agent Experience (AX)** and **Developer Experience (DX)**.

* **Hierarchical Working Memory:** By default, the Confucius SDK utilizes a **file-system-based** hierarchical memory. It organizes context into a tree structure (e.g., `instance_id/analysis.md`, `instance_id/todo.md`) to manage long-context reasoning during software tasks.
* **Context Compression:** The SDK employs an "Architect Agent" to compress conversation history into structured plans (goals, decisions, errors) to prevent context overflow while retaining reasoning logic.
* **Note-Taking Mechanism:** The SDK includes a dedicated note-taking agent that distills interaction trajectories into persistent Markdown notes, including "hindsight notes" that record failure modes to prevent repeating mistakes.

### 3. Graphiti + Neo4j: The Temporal Knowledge Layer

By integrating **Graphiti with Neo4j**, you are likely augmenting (or replacing) the Confucius SDK's default Markdown-based "long-term memory" with a graph-based structure.

* **Temporal Awareness:** Unlike flat files, Graphiti models data **bi-temporally**. It tracks when an event happened (valid time) versus when it was recorded (transaction time). This allows your agent to query the state of the world at specific points in time, which is critical for complex reasoning.
* **Edge Invalidation:** Graphiti can detect contradictions. If your agent learns a new fact that contradicts an old one (e.g., a library version requirement changes), Graphiti sets a `t_invalid` timestamp on the old edge rather than deleting it, preserving the history of the change.
* **Hybrid Retrieval:** Graphiti performs hybrid searches (Cosine similarity + BM25 + Graph traversal) within Neo4j to retrieve context without relying on slow, expensive LLM summarization steps at query time.

### Summary of Your Architecture

Your stack combines **structured scaffolding** with **relational memory**:

| Component | Role in Your Stack | Source |
| :--- | :--- | :--- |
| **Confucius SDK** | **Orchestrator**: Manages the build-test-improve loop, tool execution, and short-term hierarchical context. | |
| **Graphiti** | **Memory Engine**: Ingests unstructured interaction data and extracts entities/edges to build a dynamic knowledge graph. | |
| **Neo4j** | **Storage Backend**: Stores the graph nodes (entities), edges (relationships), and indices required by Graphiti. | |

**Why this combination is powerful:**
While Confucius SDK natively excels at managing code context via file hierarchies, it generates linear "notes" for long-term memory. By using **Graphiti/Neo4j**, you upgrade this long-term memory into a **Knowledge Graph**. This allows your agent to perform "cross-session information synthesis" and "complex temporal reasoning" that flat Markdown notes might miss.

Based on the **Confucius Code Agent (CCA)** paper and **Graphiti** documentation, the Confucius SDK does not natively store graph structures (nodes and edges) directly inside its notes. Instead, it relies on a **file-system-based hierarchical memory** comprised of Markdown documents.

However, you can **integrate** Graphiti into the Confucius SDK's workflow functionality using its **Extension** system.

### 1. Structural Difference: Markdown vs. Graph

* **Confucius SDK Notes:** The SDK's memory is explicitly designed as a **tree-structured namespace** where leaf nodes are **Markdown files** (e.g., `analysis.md`, `todo.md`). This design prioritizes **User Experience (UX)**, ensuring artifacts are human-readable and interpretable.
* **Graphiti:** Graphiti stores data as a **temporally-aware knowledge graph** in Neo4j, consisting of episodic nodes, semantic entity nodes, and edges.

### 2. Integration Method: The Extension System

You can bridge these two systems using the Confucius SDK's **Extension** architecture:

* **Extensions as Interfaces:** The SDK uses modular extensions to define tool-use behavior and handle I/O. You can register Graphiti as an extension (or via the Model Context Protocol, as seen in the Anomalon architecture).
* **The Workflow:**
    1. **Query:** The agent uses the Graphiti extension to perform a **hybrid search** (semantic + keyword) or graph traversal to retrieve relevant context (e.g., "Find all past errors related to `auth_token`").
    2. **Synthesize:** The agent processes the raw graph data (triplets/facts).
    3. **Transcribe:** The agent writes a **summarized narrative** or a **structured list** of these findings into the Confucius SDK's Markdown notes (e.g., into `research/findings.md`).

### 3. Roles in Your Stack

By integrating them this way, you leverage the strengths of each:

* **Graphiti (The "Territory"):** Acts as the **dynamic ground truth**, handling complex temporal relationships, contradictions, and incremental updates that linear text cannot manage efficiently.
* **Confucius Notes (The "Map"):** Serve as the **compressed reasoning layer**, providing a stable, human-readable plan that references the deep knowledge stored in the graph.

In the **Anomalon** reference architecture, this is explicitly implemented by exposing **Graphiti tools** (like `search_agent_knowledge`) alongside **Memory tools** (like `take_note`) to the agent, allowing it to move information fluently between the graph and its working notes.

Based on the provided sources, **Graphiti** (the core engine behind Zep) reduces latency compared to full-context retrieval and other RAG methods through three primary mechanisms: **query-time LLM avoidance**, **hybrid indexing**, and **drastic token reduction**.

### 1. Avoiding LLM Computation at Query Time

Unlike "Query-Focused Summarization" (QFS) approaches—such as Microsoft’s GraphRAG, which performs multiple LLM calls during a query to generate and combine partial answers—Graphiti avoids LLM generation steps during the retrieval phase,.

* **Pre-computation:** Graphiti incrementally updates the knowledge graph as data is ingested, resolving entities and relationships immediately rather than recomputing the graph or summaries when a user asks a question,.
* **Result:** This removes the bottleneck of LLM inference latency, allowing retrieval to occur in near-constant time regardless of the graph's size.

### 2. Efficient Hybrid Retrieval

Instead of relying on an LLM to scan or summarize context, Graphiti utilizes a lightweight **hybrid search** strategy that executes directly against the database indices,. This process includes:

* **Cosine Similarity:** Using embeddings to find semantically related nodes.
* **BM25 (Keyword Search):** Using full-text search to find exact matches.
* **Graph Traversal:** Moving through edges (relationships) to find contextually linked information.
This combination allows the system to identify relevant facts without the high latency associated with neural processing or full-context scanning.

### 3. Massive Token Reduction (Context Precision)

Compared specifically to **full-context retrieval** (where the entire conversation history is fed into the LLM), Graphiti significantly reduces the volume of data the LLM must process at inference time.

* **The Mechanism:** Graphiti retrieves only the top-k most relevant nodes and edges (e.g., specific facts and entity summaries) rather than the raw message history.
* **The Data:** In the **LongMemEval** benchmark, the full-context baseline required processing an average of **115,000 tokens** per query. In contrast, Zep (powered by Graphiti) reduced this to an average of **1,600 tokens**.
* **The Outcome:** Because LLM latency correlates with the number of input tokens, this reduction resulted in a **~90% decrease in latency** (dropping from ~28.9 seconds to ~2.58 seconds for GPT-4o),.

# Research: Memory Systems for Anomalon

**Sprint:** 112
**Status:** Research Complete - Pending Debate
**Date:** 2026-02-05
**Researcher:** Claude Opus 4.5

---

## Executive Summary

This document consolidates research on memory architectures for AI agents, focusing on three key systems:

1. **Confucius** - Hierarchical working memory + note-taking (Meta/Harvard)
2. **Graphiti** - Temporally-aware knowledge graphs (Zep AI)
3. **Neo4j** - Graph database backend for Graphiti

The goal is to design Anomalon's memory layer for agent context, learnings, and knowledge retrieval.

---

## Part 1: Confucius Code Agent Memory System

**Source:** [arXiv:2512.10398](https://arxiv.org/abs/2512.10398) (Meta/Harvard, Dec 2025)

### Overview

Confucius Code Agent (CCA) achieves 54.3% on SWE-Bench-Pro through explicit memory architecture.

> "Effective tool-based coding agents need an **explicit memory architecture**, not just a sliding window of previous messages."

### Memory Components

#### 1. Hierarchical Working Memory

| Feature | Description |
| --------- | ------------- |
| **Scope Partitioning** | Trajectory divided into scopes |
| **Summarization** | Past steps compressed for context |
| **Artifact Preservation** | Patches, error logs, design decisions retained |
| **Context Management** | Adaptive compression for long-horizon reasoning |

#### 2. Long-Term Memory (Note-Taking System)

| Feature | Description |
| --------- | ------------- |
| **Dedicated Agent** | Note-taking agent distills execution traces |
| **Format** | Persistent, hierarchical Markdown notes |
| **Content Types** | Task strategies, repository conventions, failure modes |
| **Hindsight Notes** | Capture what went wrong for future avoidance |
| **Cross-Session** | Notes reusable across sessions |

#### 3. SDK Components

* **Unified Orchestrator** with hierarchical working memory
* **Persistent Note-Taking System**
* **Modular Extension Interface** for tools
* **Meta-Agent** for automated synthesis and refinement

### Key Design Principles

1. Memory must be explicit, not implicit in context window
2. Notes are structured Markdown (human + agent readable)
3. Failure modes captured as "hindsight notes"
4. Repository-specific conventions learned and stored
5. Build-test-improve loop for continuous refinement

---

## Part 2: Graphiti Knowledge Graph Memory

**Source:** [Zep AI / GitHub](https://github.com/getzep/graphiti)
**Paper:** [arXiv:2501.13956](https://arxiv.org/abs/2501.13956)

### Overview

Graphiti is a framework for building temporally-aware knowledge graphs for AI agent memory. It achieves 94.8% on Deep Memory Retrieval benchmark (vs MemGPT 93.4%).

> "A flexible, real-time memory layer built on temporally aware knowledge graphs."

### Architecture

#### Core Concepts

| Concept | Description |
| --------- | ------------- |
| **Episodes** | Ingested events or messages (execution traces) |
| **Entities** | Extracted nodes (agents, tasks, concepts, people) |
| **Relationships** | Edges connecting entities |
| **Bi-Temporal Model** | Tracks event time AND ingestion time |
| **Validity Intervals** | Each edge has `t_valid` and `t_invalid` timestamps |

#### Data Flow

```
Incoming Data (Episode)
        ↓
Entity Extraction (LLM)
        ↓
Entity Resolution (deduplicate against existing nodes)
        ↓
Relationship Extraction
        ↓
Conflict Resolution (temporal metadata)
        ↓
Graph Storage (Neo4j)
```

### Search Capabilities

| Method | Description |
| -------- | ------------- |
| **Semantic Search** | Vector embeddings for similarity |
| **Keyword Search** | BM25 for exact matches |
| **Graph Traversal** | Follow relationships |
| **Hybrid** | All three combined |

**Performance:** 300ms P95 latency, no LLM calls during retrieval.

### Conflict Resolution

When new knowledge conflicts with existing:

1. Use temporal metadata to determine which is newer
2. Update or invalidate (not discard) outdated information
3. Preserve historical accuracy
4. Avoid large-scale recomputation

### Supported Backends

| Backend | Version |
| --------- | --------- |
| Neo4j | 5.26+ |
| FalkorDB | 1.1.2+ |
| Kuzu | 0.11.2+ |
| Amazon Neptune | Database Cluster or Analytics Graph |

### LLM Support

* OpenAI (default)
* Anthropic
* Groq

### MCP Server

Graphiti provides an [MCP server](https://github.com/getzep/graphiti/blob/main/mcp_server/README.md) for Claude Code integration:
* Episode management (add, retrieve, delete)
* Entity management (search, manage nodes/relationships)

---

## Part 3: Neo4j Graph Database

**Source:** [neo4j.com](https://neo4j.com/)

### Overview

Neo4j is a native graph database optimized for connected data queries.

### Relevant Features for Anomalon

| Feature | Use Case |
| --------- | ---------- |
| **Cypher Query Language** | Query relationships naturally |
| **Vector Indexes** | Semantic search on embeddings |
| **BM25 Indexes** | Keyword search |
| **ACID Transactions** | Data consistency |
| **Causal Clustering** | High availability |

### Integration with Graphiti

Neo4j serves as Graphiti's primary storage backend:
* Stores entity nodes and relationship edges
* Provides index infrastructure (vector + BM25)
* Enables fast graph traversal
* Scales with graph size via indexing

---

## Part 4: Comparison Matrix

### Memory Type Comparison

| Feature | Confucius (Filesystem) | Graphiti (Neo4j) |
| --------- | ------------------------ | ------------------ |
| **Storage** | Markdown files | Graph database |
| **Structure** | Hierarchical notes | Nodes + edges |
| **Query** | File read, grep | Cypher, semantic search |
| **Temporal** | Git history | Bi-temporal model |
| **Human Readable** | Yes | Requires tooling |
| **Git Versioned** | Yes | No |
| **Semantic Search** | No (needs external) | Yes (built-in) |
| **Relationship Queries** | No | Yes |
| **Conflict Resolution** | Manual | Automatic |
| **Latency** | File I/O | ~300ms P95 |

### Strengths & Weaknesses

| System | Strengths | Weaknesses |
|--------|-----------|------------|
| **Confucius** | Human-readable, git-versioned, simple | No semantic search, manual conflict resolution |
| **Graphiti** | Semantic search, temporal queries, auto-conflict resolution | Requires Neo4j infra, not git-versioned |

---

## Part 5: Proposed Anomalon Architecture

### Dual-Storage Model

Both systems are complementary, not competing:

```
┌─────────────────────────────────────────────────────────────────┐
│                    ANOMALON MEMORY LAYER                        │
├─────────────────────────────────────────────────────────────────┤
│                                                                 │
│  ┌─────────────────────┐      ┌─────────────────────┐          │
│  │   FILESYSTEM        │      │   GRAPHITI/NEO4J    │          │
│  │   (.anomalon/)      │      │   (Knowledge Graph) │          │
│  │                     │      │                     │          │
│  │  - Markdown notes   │      │  - Episodes         │          │
│  │  - Git versioned    │      │  - Entities         │          │
│  │  - Human readable   │      │  - Relationships    │          │
│  │  - Audit trail      │      │  - Temporal edges   │          │
│  │  - PR reviewable    │      │  - Semantic search  │          │
│  └─────────────────────┘      └─────────────────────┘          │
│           ↑                            ↑                        │
│           │                            │                        │
│           └──────────┬─────────────────┘                        │
│                      │                                          │
│              ┌───────┴───────┐                                  │
│              │ Note-Taking   │                                  │
│              │ Agent         │                                  │
│              │ (Confucius)   │                                  │
│              └───────────────┘                                  │
│                      ↑                                          │
│                      │                                          │
│              ┌───────┴───────┐                                  │
│              │ Execution     │                                  │
│              │ Trace         │                                  │
│              └───────────────┘                                  │
└─────────────────────────────────────────────────────────────────┘
```

### Directory Structure

```
.anomalon/
├── calibration/                    # Commitments/Outcomes (formerly BLOBs)
│   └── agents/{agent_name}/
│       ├── {date}_{task}_commitment.json
│       └── {date}_{task}_outcome.json
│
├── artifacts/
│   ├── memories/                   # Confucius-style notes
│   │   ├── agents/{agent_name}/
│   │   │   ├── strategies.md
│   │   │   ├── conventions.md
│   │   │   └── hindsight/{date}_{task}.md
│   │   ├── sprints/{sprint_id}/
│   │   │   └── lessons_learned.md
│   │   └── global/
│   │       └── repository_patterns.md
│   │
│   └── execution_logs/             # Raw traces (optional)
│       └── {date}_{agent}_{task}.log
│
└── sprints/                        # Sprint artifacts (existing)
```

### Query Routing

| Query Type | Route To |
| ------------ | ---------- |
| "What did agent X learn last sprint?" | Filesystem (memories/) |
| "Find all agents that worked on database tasks" | Graphiti (semantic + graph) |
| "Show me the hindsight note for STORY-106-001" | Filesystem (direct path) |
| "What was our understanding of X on date Y?" | Graphiti (temporal query) |
| "Audit trail for calibration decisions" | Filesystem (git log) |

---

## Part 6: Open Questions for Debate

### 1. Filesystem vs Graphiti Boundary

Where does one end and the other begin?
* Option A: Filesystem for human-facing, Graphiti for agent-facing
* Option B: Filesystem as source of truth, Graphiti as queryable index
* Option C: Different data types to different stores

### 2. Note-Taking Agent Implementation

* Should it run after every task? Every sprint? On-demand?
* What triggers hindsight note creation (failure only, or all tasks)?
* Who reviews notes before storage (human, Symmetry Hunter)?

### 3. Graphiti MCP Integration

* Enable Graphiti MCP server in `.claude/mcp.json`?
* What entities should be extracted (agents, tasks, skills, concepts)?
* How to handle episode ingestion (automatic from execution logs)?

### 4. Neo4j Infrastructure

* Local development: Docker container?
* Production: Managed service (Neo4j Aura)?
* Fallback if Neo4j unavailable?

### 5. Migration Path

* How to bootstrap Graphiti from existing artifacts?
* Backfill from sprint retrospectives and SKILL.md history?

---

## References

### Papers

- [Confucius Code Agent (arXiv:2512.10398)](https://arxiv.org/abs/2512.10398)
* [Zep Temporal Knowledge Graph (arXiv:2501.13956)](https://arxiv.org/abs/2501.13956)

### Documentation

- [Graphiti GitHub](https://github.com/getzep/graphiti)
* [Graphiti MCP Server](https://github.com/getzep/graphiti/blob/main/mcp_server/README.md)
* [Neo4j Developer Blog: Graphiti](https://neo4j.com/blog/developer/graphiti-knowledge-graph-memory/)
* [Zep Documentation](https://help.getzep.com/)

### Articles

- [Building AI Agents with Knowledge Graph Memory](https://medium.com/@saeedhajebi/building-ai-agents-with-knowledge-graph-memory-a-comprehensive-guide-to-graphiti-3b77e6084dec)
* [MarkTechPost: Confucius Code Agent](https://www.marktechpost.com/2026/01/09/meta-and-harvard-researchers-introduce-the-confucius-code-agent-cca-a-software-engineering-agent-that-can-operate-at-large-scale-codebases/)

---

*Research complete. Debate pending.*

— Claude Opus 4.5, Sprint 112
