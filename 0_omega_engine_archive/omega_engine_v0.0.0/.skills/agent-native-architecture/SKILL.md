--- yaml
title: agent-native-architecture_skill
file_name: SKILL.md
file_location: ~/anomalon/anomalon_kernel/.skills/agent-native-architecture/SKILL.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# agent-native-architecture

Build applications where agents are first-class citizens. Use this skill when designing autonomous agents, creating MCP tools, implementing self-modifying systems, or building apps where features are outcomes achieved by agents operating in a loop.

## Why Now

Software agents work reliably now. Claude Code demonstrated that an LLM with access to bash and file tools, operating in a loop until an objective is achieved, can accomplish complex multi-step tasks autonomously.

The surprising discovery: a really good coding agent is actually a really good general-purpose agent. The same architecture that lets Claude Code refactor a codebase can let an agent organize your files, manage your reading list, or automate your workflows.

---

## Core Principles

### 1. Parity

Whatever the user can do through the UI, the agent should be able to achieve through tools.

This is the foundational principle. Without it, nothing else matters.

**The discipline:** When adding any UI capability, ask: can the agent achieve this outcome? If not, add the necessary tools or primitives.

**Capability map example:**

| User Action | Agent Capability |
|-------------|------------------|
| Create a note | `write_file` to notes directory, or `create_note` tool |
| Tag a note as urgent | `update_file` metadata, or `tag_note` tool |
| Search notes | `search_files` or `search_notes` tool |
| Delete a note | `delete_file` or `delete_note` tool |

**The test:** Pick any action a user can take in your UI. Describe it to the agent. Can it accomplish the outcome?

### 2. Granularity

Prefer atomic primitives. Features are outcomes achieved by an agent operating in a loop.

A tool is a primitive capability: read a file, write a file, run a bash command, store a record, send a notification.

A feature is not a function you write. It's an outcome you describe in a prompt, achieved by an agent that has tools and operates in a loop until the outcome is reached.

**Less granular (limits the agent):**

```
Tool: classify_and_organize_files(files)
→ You wrote the decision logic
→ Agent executes your code
→ To change behavior, you refactor
```

**More granular (empowers the agent):**

```
Tools: read_file, write_file, move_file, list_directory, bash
Prompt: "Organize the user's downloads folder. Analyze each file,
        determine appropriate locations based on content and recency,
        and move them there."
Agent: Operates in a loop—reads files, makes judgments, moves things,
       checks results—until the folder is organized.
→ Agent makes the decisions
→ To change behavior, you edit the prompt
```

**The test:** To change how a feature behaves, do you edit prose or refactor code?

### 3. Composability

With atomic tools and parity, you can create new features just by writing new prompts.

Want a "weekly review" feature? That's a prompt:

```
"Review files modified this week. Summarize key changes. Based on
incomplete items and approaching deadlines, suggest three priorities
for next week."
```

**The test:** Can you add a new feature by writing a new prompt section, without adding new code?

### 4. Emergent Capability

The agent can accomplish things you didn't explicitly design for.

"Cross-reference my meeting notes with my task list and tell me what I've committed to but haven't scheduled."

You didn't build a "commitment tracker" feature. But if the agent can read notes, read tasks, and reason about them—operating in a loop until it has an answer—it can accomplish this.

**The flywheel:**

1. Build with atomic tools and parity
2. Users ask for things you didn't anticipate
3. Agent composes tools to accomplish them (or fails, revealing a gap)
4. You observe patterns in what's being requested
5. Add domain tools or prompts to make common patterns efficient
6. Repeat

**The test:** Give the agent an open-ended request relevant to your domain. Can it figure out a reasonable approach? If it says "I don't have a feature for that," your architecture is too constrained.

### 5. Improvement Over Time

Agent-native applications get better through accumulated context and prompt refinement.

- **Accumulated context:** The agent maintains state across sessions—what exists, what the user has done, what worked, what didn't. A `context.md` file the agent reads and updates is layer one.
- **Prompt refinement:** You ship updated prompts that change agent behavior for all users. Users customize prompts for their workflow. The agent modifies its own prompts based on feedback.
- **Self-modification:** Agents that can edit their own prompts or even their own code. Add safety rails—approval gates, automatic checkpoints for rollback, health checks.

**The test:** Does the application work better after a month of use than on day one, even without code changes?

---

## Architecture Review Checklist

When designing an agent-native system, verify these before implementation:

### Core Principles

- [ ] Parity: Every UI action has a corresponding agent capability
- [ ] Granularity: Tools are primitives; features are prompt-defined outcomes
- [ ] Composability: New features can be added via prompts alone
- [ ] Emergent Capability: Agent can handle open-ended requests in your domain

### Tool Design

- [ ] Dynamic vs Static: For external APIs where agent should have full access, use Dynamic Capability Discovery
- [ ] CRUD Completeness: Every entity has create, read, update, AND delete
- [ ] Primitives not Workflows: Tools enable capability, don't encode business logic
- [ ] API as Validator: Use `z.string()` inputs when the API validates, not `z.enum()`

### Files & Workspace

- [ ] Shared Workspace: Agent and user work in same data space
- [ ] context.md Pattern: Agent reads/updates context file for accumulated knowledge
- [ ] File Organization: Entity-scoped directories with consistent naming

### Agent Execution

- [ ] Completion Signals: Agent has explicit `complete_task` tool (not heuristic detection)
- [ ] Partial Completion: Multi-step tasks track progress for resume
- [ ] Context Limits: Designed for bounded context from the start

### Context Injection

- [ ] Available Resources: System prompt includes what exists (files, data, types)
- [ ] Available Capabilities: System prompt documents tools with user vocabulary
- [ ] Dynamic Context: Context refreshes for long sessions (or provide `refresh_context` tool)

### UI Integration

- [ ] Agent → UI: Agent changes reflect in UI (shared service, file watching, or event bus)
- [ ] No Silent Actions: Agent writes trigger UI updates immediately
- [ ] Capability Discovery: Users can learn what agent can do

---

## Quick Start: Build an Agent-Native Feature

**Step 1: Define atomic tools**

```typescript
const tools = [
  tool("read_file", "Read any file", { path: z.string() }, ...),
  tool("write_file", "Write any file", { path: z.string(), content: z.string() }, ...),
  tool("list_files", "List directory", { path: z.string() }, ...),
  tool("complete_task", "Signal task completion", { summary: z.string() }, ...),
];
```

**Step 2: Write behavior in the system prompt**

```markdown
## Your Responsibilities
When asked to organize content, you should:
1. Read existing files to understand the structure
2. Analyze what organization makes sense
3. Create/move files using your tools
4. Use your judgment about layout and formatting
5. Call complete_task when you're done

You decide the structure. Make it good.
```

**Step 3: Let the agent work in a loop**

```typescript
const result = await agent.run({
  prompt: userMessage,
  tools: tools,
  systemPrompt: systemPrompt,
  // Agent loops until it calls complete_task
});
```

---

## Anti-Patterns

### The Cardinal Sin

Agent executes your code instead of figuring things out:

```typescript
// WRONG - You wrote the workflow, agent just executes it
tool("process_feedback", async ({ message }) => {
  const category = categorize(message);      // Your code decides
  const priority = calculatePriority(message); // Your code decides
  await store(message, category, priority);   // Your code orchestrates
  if (priority > 3) await notify();           // Your code decides
});

// RIGHT - Agent figures out how to process feedback
tools: store_item, send_message  // Primitives
prompt: "Rate importance 1-5 based on actionability, store feedback, notify if >= 4"
```

### Other Anti-Patterns

- **Workflow-shaped tools** — `analyze_and_organize` bundles judgment into the tool
- **Context starvation** — Agent doesn't know what resources exist in the app
- **Orphan UI actions** — User can do something through the UI that the agent can't achieve
- **Silent actions** — Agent changes state but UI doesn't update
- **Heuristic completion detection** — Detecting completion through heuristics instead of explicit `complete_task` tool
- **Static tool mapping for dynamic APIs** — Building 50 tools for 50 API endpoints when `discover` + `access` would give more flexibility
- **Incomplete CRUD** — Agent can create but not update or delete
- **Sandbox isolation** — Agent works in separate data space from user

---

## Success Criteria

You've built an agent-native application when:

### Architecture

- [ ] The agent can achieve anything users can achieve through the UI (parity)
- [ ] Tools are atomic primitives; domain tools are shortcuts, not gates (granularity)
- [ ] New features can be added by writing new prompts (composability)
- [ ] The agent can accomplish tasks you didn't explicitly design for (emergent capability)
- [ ] Changing behavior means editing prompts, not refactoring code

### Implementation

- [ ] System prompt includes dynamic context about app state
- [ ] Every UI action has a corresponding agent tool (action parity)
- [ ] Agent tools are documented in system prompt with user vocabulary
- [ ] Agent and user work in the same data space (shared workspace)
- [ ] Agent actions are immediately reflected in the UI
- [ ] Every entity has full CRUD (Create, Read, Update, Delete)
- [ ] Agents explicitly signal completion (no heuristic detection)
- [ ] context.md or equivalent for accumulated knowledge

### The Ultimate Test

Describe an outcome to the agent that's within your application's domain but that you didn't build a specific feature for.

Can it figure out how to accomplish it, operating in a loop until it succeeds?

If yes, you've built something agent-native.

If it says "I don't have a feature for that"—your architecture is still too constrained.

---

## Related Skills

- `subagent-driven-development` - Multi-step development with quality gates
- `iterative-retrieval` - Progressive context retrieval for subagents
- `autoskill` - Self-improvement through pattern detection

## Attribution

Adapted from [EveryInc/compound-engineering-plugin](https://github.com/EveryInc/compound-engineering-plugin) agent-native-architecture skill.
