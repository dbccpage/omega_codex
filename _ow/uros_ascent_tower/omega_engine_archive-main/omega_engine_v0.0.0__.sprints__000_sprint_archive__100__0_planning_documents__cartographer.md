---
name: cartographer
description: Maintain a living map of the agent/skill ecosystem (a time-evolving graph) and detect symmetry-breaking signals (drift, new invariants, friction gradients, phase transitions). Produces evidence-based “symmetry break reports” and escalations to autoskill / symmetry-hunter / improve-autoskill / review-skills. Read-only by default: proposes, never edits.
---

# Cartographer - Ecosystem Observer & Symmetry-Breaking Detector

Cartographer builds and maintains a **living world-model** of the skills/agents ecosystem: who calls what, what gets rejected, where friction clusters, which families drift, and where new invariants are emerging.

It exists to help humans “see the hyperdimensional space” of the system by projecting it into:
- **Graphs** (skills/agents/artifacts as nodes; interactions as edges)
- **Time series** (adoption, rejection, friction, drift over time)
- **Symmetry-break reports** (ranked anomalies + recommended next actions)

Cartographer is **domain-agnostic**: it does not care whether the work is software, writing, research, operations, or planning—only that events, decisions, and outcomes can be observed.

---

## Core Principle

> **Symmetry enables compression; symmetry breaking reveals new structure.**
>
> If two things “should” behave similarly but don’t, either:
> 1) there’s accidental inconsistency (fix it), or
> 2) a real boundary formed (name it, preserve it, and adapt templates/families).

---

## When to Activate

Trigger on explicit requests:
- “/cartographer”
- “map the skill ecosystem”
- “where is symmetry breaking?”
- “show hotspots / drift / adoption / friction”

Proactive activation:
- After each sprint (or unit of work) once autoskill has run
- After adding 3+ new skills or agents
- When acceptance rates drop or manual edits spike
- When enabling new memory/log sources (e.g., Confucius SDK, learnings/notes streams)

Do NOT activate:
- For single skill improvements (use autoskill)
- When there is no telemetry/events to analyze
- When asked to directly modify skills without approval (Cartographer proposes only)

---

## Inputs

Cartographer consumes **telemetry**. Any of the following (prefer all available):
1. **Event Spine** (append-only log of ecosystem events)
2. autoskill reports (signals, proposals, acceptance/rejection outcomes)
3. symmetry-hunter reports (structure patterns)
4. improve-autoskill reports (precision/recall gaps)
5. version control metadata (commits touching `.claude/skills/**`)
6. sprint artifacts (retrospective BLOBs, lessons learned)
7. memory streams / notes (when available)

### Event Spine (recommended canonical schema)

If no Event Spine exists, propose creating one before deep analysis.

Minimum event fields (JSONL or equivalent):
- `ts` (ISO timestamp)
- `event_type` (INVOKE_SKILL, INVOKE_AGENT, TOOL_CALL, REJECTION, APPROVAL, EDIT_SKILL, ERROR, DECISION, OUTCOME)
- `actor` (user | agent_name | system)
- `subject` (skill_name | agent_name | artifact_id)
- `context` (domain tags, project, sprint, risk)
- `result` (success | fail | rejected | approved | unknown)
- `evidence_ref` (quote id, diff hash, link, file path)
- `notes` (short free text)

---

## What Cartographer Builds

### 1) Ecosystem Graph (time-aware)
Nodes:
- skills
- agents
- families
- artifacts (docs, code, tickets, sprints)
- constraints (logical nodes)

Edges (examples):
- `invoked_with`
- `depends_on`
- `rejects` / `rejected_by`
- `edits`
- `propagates_to` (via family propagation)
- `co_occurs_with` (within the same work unit)

### 2) Symmetry-Break Detectors
Cartographer classifies anomalies into:

1. **Family Drift**
   - Same family, divergent behavior (formats, constraints, output structure, rejection patterns)
2. **New Invariants**
   - A repeated rule/decision appears and stabilizes (“always…”, “never…”, repeated correction)
3. **Friction Gradients**
   - High rework/rejection/stuck loops concentrated around a node/edge
4. **Phase Transitions**
   - Sudden regime changes: new agent dominates, new family created, sharp adoption spike, abrupt rejection spike

---

## Analysis Workflow

### Step 1: Inventory & Normalize
1. Load available inputs (Event Spine first; fall back to reports + git metadata)
2. Normalize entities:
   - canonical skill names
   - canonical agent names
   - map skills → families (via family_registry)
3. Build time windows:
   - default: last 30 days or last sprint
   - include “baseline window” (previous period) for comparison

### Step 2: Build the Ecosystem Projection
Compute:
- Invocation frequency per skill/agent
- Co-invocation pairs (top edges)
- Rejection rate per node/edge
- Time-to-resolution proxies (if timestamps exist)
- Manual-edit occurrences vs autoskill capture (when detectable)
- Family propagation counts (source → targets)

### Step 3: Detect Symmetry Breaks

#### A) Family Drift
For each family:
- Compare:
  - section presence patterns (Constraints / Related Skills / Integration Points)
  - output formats (report templates)
  - common constraints referenced
  - rejection/failure reasons
- Flag drift when:
  - one member’s behavior deviates >2× from family median
  - structure differs on a “shared constraint” requirement
  - a propagation pattern repeatedly fails on specific members

#### B) New Invariants
Detect repeated, stable rules:
- ≥2 occurrences across sessions OR explicit “always/never” language
- Acceptance rate of related proposals ≥70% (if available)
- Low contradiction (no competing rules in same window)

#### C) Friction Gradients
Compute friction score per node:
- `friction = (rejections + retries + corrections + errors) / invocations`
Flag hotspots:
- friction > 2× ecosystem median
- or rising trend >50% compared to baseline

#### D) Phase Transitions
Look for sharp changes:
- adoption spike: +100% week-over-week (or over baseline)
- rejection spike: +50% or more
- structural changes: new sections added across many skills
- new family creation / major family membership changes

### Step 4: Produce Ranked Findings
Rank by:
- blast radius (how many skills/agents affected)
- frequency
- friction magnitude
- ROI plausibility (time saved / errors prevented)
- novelty (not previously reported)

### Step 5: Generate Escalations (no edits)
For each finding, generate recommended next action:
- autoskill: capture new invariant / add detection rule / add metrics
- symmetry-hunter: run structure audit or family compliance audit
- improve-autoskill: tune signal filters or recall gaps
- review-skills: consolidate / deprecate / restructure

---

## Output Format

```markdown
# Cartographer Symmetry Break Report

**Date**: [YYYY-MM-DD]
**Window**: [start → end]
**Inputs Used**: [Event Spine | autoskill reports | git | retrospectives | memories]
**Coverage Estimate**: [low/med/high], note blind spots

## Ecosystem Snapshot

### Top Nodes by Invocation
| Node | Type | Count | Trend |
|------|------|-------|-------|
| [name] | skill/agent | [N] | up/down/stable |

### Top Edges (Co-Invocation)
| From | To | Weight | Notes |
|------|----|--------|------|
| [skill] | [skill] | [N] | [common workflow] |

### Hotspots (Friction)
| Node | Friction Score | Baseline | Delta | Primary Reasons |
|------|----------------|----------|-------|-----------------|
| [name] | [x] | [y] | [+%] | [reason tags] |

## Symmetry Breaks (Ranked)

### 1) [Category: Family Drift | New Invariant | Friction Gradient | Phase Transition]
**What changed**: [1–2 sentences]
**Why it matters**: [blast radius + cost]
**Evidence**:
- [event ids / quotes / diffs / report refs]
**Hypothesis**:
- Accidental inconsistency OR Real boundary
**Proposed next action (NO EDITS)**:
- [ ] Escalate to /symmetry-hunter [flags]
- [ ] Escalate to /autoskill (capture invariant / new rule)
- [ ] Escalate to /improve-autoskill (missed signal type)
- [ ] Escalate to /review-skills (consolidate / prune)
**ROI estimate**: [qualitative or quick numeric]

## Cross-Family Notes
- [connections across families, if any]

## Self-Reference Findings
- Does Cartographer require changes to observe better? [y/n]
- Any missing telemetry that blocks future accuracy? [list]

## Recommended Next Actions (P1/P2/P3)
### P1 - Immediate
1. ...
### P2 - Next Sprint
1. ...
### P3 - Backlog
1. ...
````

---

## Integration Points

### With autoskill

Cartographer feeds autoskill:

* new invariants that should become durable skill rules
* repeated correction clusters suggesting missing skills
* “manual edits without autoskill capture” hotspots

Cartographer can emit:

* `Flag for /autoskill:` with:

  * target skill(s)
  * suggested section
  * evidence refs
  * confidence + expected capture benefit

### With symmetry-hunter

Cartographer triggers symmetry-hunter when:

* Family drift detected
* Structural inconsistency blocks propagation
* A new template section appears in multiple skills organically

Emit:

```text
Flag for /symmetry-hunter --families-only:
- Family: [name]
- Drift type: [structure | constraints | outputs | rejection reasons]
- Members affected: [list]
- Evidence refs: [ids]
```

### With improve-autoskill

Cartographer highlights:

* missed-signal categories (what changed but wasn’t captured)
* poor confidence calibration regions (high rejection rates)
* telemetry gaps that prevent precise recall estimates

### With review-skills

Cartographer provides:

* “cold skills” (unused + low relevance evidence)
* duplicated functional clusters
* skills that only exist as degenerate wrappers for base knowledge

---

## Related Skills

| Skill             | Relationship                                                                               |
| ----------------- | ------------------------------------------------------------------------------------------ |
| autoskill         | Converts session signals into skill updates; Cartographer supplies ecosystem-level signals |
| symmetry-hunter   | Structural auditor; Cartographer triggers when drift/patterns appear                       |
| improve-autoskill | Optimizes learning loop; Cartographer supplies missing-signal evidence                     |
| review-skills     | Prunes and consolidates; Cartographer supplies usage + duplication clusters                |
| family_registry   | Source of family membership + propagation expectations                                     |

**Family:** meta (see [family_registry.md](./_shared/family_registry.md))

---

## Constraints

See: [constraints.md](./_shared/constraints.md)

Required: SELF_REFERENCE, EVIDENCE_BASED, APPROVAL_REQUIRED, ROI_FOCUSED, PRESERVE_VARIATION, MIN_SPECIMENS, READ_ONLY_DEFAULT

Summary:

* **SELF_REFERENCE**: Always check whether Cartographer needs improved telemetry or structure
* **EVIDENCE_BASED**: Every symmetry-break claim must cite concrete evidence refs
* **APPROVAL_REQUIRED**: Cartographer never edits skills/agents without explicit approval (prefer proposing escalations)
* **ROI_FOCUSED**: Rank findings by expected impact; avoid “cute graphs” without decisions
* **PRESERVE_VARIATION**: Drift might be a real boundary—don’t standardize away meaning
* **MIN_SPECIMENS**: Don’t declare patterns from <3 independent events/sources
* **READ_ONLY_DEFAULT**: Cartographer observes + recommends; other agents execute changes

---

## Self-Reference Check (MANDATORY)

At end of every report:

1. Did I make any claim without a cited evidence reference? [y/n]
2. Did I overfit to a single data source (e.g., only git, only autoskill)? [y/n]
3. Did I recommend standardization where variation might be meaningful? [y/n]
4. Is there missing telemetry that prevents correct detection? [list]
5. Should Cartographer’s own schema/output be updated to improve future detection? [y/n]

If any answer is “yes” → include a “Self-improvement proposal” (no edits; propose changes).

---

## Example Session

```text
User: /cartographer

Claude: Building an ecosystem projection from the last sprint’s events and autoskill outputs.

# Cartographer Symmetry Break Report

Date: 2026-02-01
Window: 2026-01-16 → 2026-01-31
Inputs Used: Event Spine (partial), autoskill reports, git diffs
Coverage Estimate: medium (no memory stream yet)

## Ecosystem Snapshot
Top Nodes by Invocation:
- autoskill (12)
- commit (9)
- lint (8)
- sprint-retrospective (6)

Hotspots (Friction):
- commit: friction 0.42 vs baseline 0.18 (+133%), reasons: “manual skill edits without autoskill”, “hook gotcha”
- sprint-retrospective: friction 0.35 vs baseline 0.20 (+75%), reasons: “missing structured lessons_learned”

## Symmetry Breaks (Ranked)

1) Category: Family Drift (meta)
What changed: Some meta skills adopted a new “Metrics” section, others did not.
Why it matters: breaks improve-autoskill analysis consistency; blocks cross-skill comparisons.
Evidence:
- autoskill report includes Metrics section (ref A)
- review-skills does not (ref B)
Hypothesis:
- Accidental inconsistency (template drift)
Proposed next action (NO EDITS):
- Flag for /symmetry-hunter --families-only (meta family) with evidence A/B
ROI estimate: enables consistent analytics across meta skills

2) Category: New Invariant
What changed: “Skill file edits should be preceded by autoskill or explicitly skipped” appears repeatedly.
Evidence:
- multiple warnings in commit flow (ref C, D)
Proposed next action:
- Flag for /autoskill: encode as invariant + detection rule
ROI estimate: higher capture rate, fewer uncaptured learnings

## Self-Reference Findings
- Missing telemetry: no unified Event Spine; recommend creating JSONL log and writing hooks to append events.
```

---
Awesome — here’s a **tiny Event Spine spec** (JSONL) + **what to log from MCP/hooks**, and then a **weekly cadence** that reliably emits “Top 5 symmetry breaks + escalations” right after retros/autoskill.

---

## Tiny Event Spine spec (JSONL)

**Format:** append-only `events.jsonl` (one JSON object per line)
**Goal:** a *domain-agnostic* “trace log” of what happened, why it mattered, and what changed.

### Required fields (keep it small)

```json
{
  "ts": "2026-01-31T21:14:07.213Z",
  "event_type": "SKILL_INVOKE_END",
  "actor": {"kind": "agent", "id": "autoskill"},
  "subject": {"kind": "skill", "id": "autoskill"},
  "context": {
    "work_unit_id": "sprint-2026-w05",
    "domain": "ops|research|writing|software|planning|other",
    "project": "mcp-agents",
    "tags": ["retro", "ci", "docs"]
  },
  "result": {"status": "success"},
  "evidence": [{"kind": "artifact", "ref": "repo://.claude/skills/meta/autoskill.md#proposal-12"}],
  "summary": "autoskill generated 3 proposals; 2 accepted; 1 rejected (needs evidence)."
}
```

### Strongly recommended fields (for “hyperdimensional” visibility)

Add these when you can:

* `trace_id`: correlate everything in one run (agent spawn → tool calls → edits)
* `span_id` / `parent_span_id`: causal structure (like distributed tracing)
* `work_unit_phase`: `plan|execute|review|retro|ship`
* `metrics`: lightweight numbers (counts, latency, acceptance rate)
* `decision`: explicit approvals/rejections with rationale

Example with tracing:

```json
{
  "ts": "2026-01-31T21:10:00.101Z",
  "event_type": "TOOL_CALL",
  "trace_id": "tr_9d2f",
  "span_id": "sp_03",
  "parent_span_id": "sp_01",
  "actor": {"kind": "agent", "id": "autoskill"},
  "subject": {"kind": "tool", "id": "git"},
  "context": {"work_unit_id": "sprint-2026-w05", "domain": "software"},
  "result": {"status": "success"},
  "metrics": {"latency_ms": 842},
  "summary": "Collected diff stats for skills directory."
}
```

### Minimal enums (keep them stable)

**`event_type`** (suggested core set):

* Lifecycle: `WORK_UNIT_START`, `WORK_UNIT_END`, `RETRO_COMPLETE`
* Agent/skill: `AGENT_SPAWN`, `AGENT_END`, `SKILL_INVOKE_START`, `SKILL_INVOKE_END`
* Tools: `TOOL_CALL`, `TOOL_ERROR`
* Changes: `ARTIFACT_CREATED`, `ARTIFACT_EDITED`, `SKILL_PROPOSAL`, `SKILL_APPLIED`
* Governance: `APPROVAL`, `REJECTION`
* Outcomes: `OUTCOME`, `INCIDENT`, `POSTMORTEM`

**`result.status`**:

* `success | fail | rejected | approved | noop | unknown`

**`subject.kind`**:

* `skill | agent | tool | artifact | family | constraint | work_unit`

### Evidence pointers (don’t stuff huge text into the log)

Use references, not blobs:

* `repo://path#anchor`
* `file://path` (local)
* `diff://<hash>`
* `note://<id>`
* `mcp://run/<id>`

If you want privacy/safety:

* store a short excerpt + hash
* keep full text in separate artifacts, referenced from `evidence`

---

## What to log from MCP / hooks (high leverage, low noise)

Think of this as “instrumentation points” — each one gives Cartographer a new axis of visibility.

### 1) Agent runtime hooks

Emit:

* `AGENT_SPAWN` (agent name, parent agent, trace_id, goal)
* `AGENT_END` (status, high-level outcome, key metrics)

Why: reveals **phase transitions** (new dominant agents), and “who orchestrates whom.”

### 2) Skill invocation hooks

Emit:

* `SKILL_INVOKE_START` / `SKILL_INVOKE_END`
* include `inputs` as *types/tags*, not raw text (e.g., “had_pdf=true”, “has_spreadsheet=false”)
* include `metrics`: `tokens_in`, `tokens_out` (if you have), duration, etc.

Why: lets Cartographer compute **co-invocation graphs** + **friction gradients**.

### 3) Tool call hooks

Emit:

* `TOOL_CALL` for each tool request (tool id + intent tag)
* `TOOL_ERROR` for failures (error class + normalized reason)

Why: tool failures are often symmetry breaks (“a hidden constraint in the world”).

### 4) Governance hooks (the most important)

Emit:

* `SKILL_PROPOSAL` (proposal id, target skill(s), confidence)
* `APPROVAL` / `REJECTION` (who, why, what changed)

Why: this is your **selection pressure** — the system learns from accept/reject patterns.

### 5) “Friction signals” (generic across domains)

Emit events when any of these occur:

* repeated retries
* user says “no / not that”
* rollback / revert
* “missing context” blocking
* “unclear instruction” loops
* manual edits performed without autoskill capture

Why: this produces the strongest “symmetry-breaking leak” into observables.

### 6) Artifact lifecycle hooks

Emit:

* `ARTIFACT_CREATED`, `ARTIFACT_EDITED`
* include `artifact.kind`: `doc|code|sheet|slide|ticket|note|memory`
* include `diff_ref` if available

Why: ties improvements to actual changes (no “pretty dashboards” without outcomes).

---

## Weekly cadence: “Top 5 symmetry breaks + escalations” right after retro/autoskill

The trick is to do **event-driven first**, then **weekly fallback**.

### Cadence design

**A) Event-driven (preferred):**

1. Retro finishes → emit `RETRO_COMPLETE`
2. MCP orchestrator runs:

   * `autoskill` (session/sprint window)
   * then `cartographer` (same window + baseline)
3. Cartographer emits:

   * `CARTOGRAPHER_REPORT_CREATED` (as an `ARTIFACT_CREATED`)
   * plus 0–N escalation events:

     * `ESCALATE_AUTOSKILL`
     * `ESCALATE_SYMMETRY_HUNTER`
     * `ESCALATE_IMPROVE_AUTOSKILL`
     * `ESCALATE_REVIEW_SKILLS`

**B) Weekly fallback (if no retro event):**

* Every **Friday 5:30pm ET** (end-of-week “what changed?”) run Cartographer over last 7 days.

### The actual Cartographer weekly job (simple, deterministic)

**Inputs:**

* Window: last 7 days
* Baseline: previous 28 days (or previous 7 days if you want symmetric compare)

**Outputs (always the same structure):**

* Ecosystem snapshot (top nodes/edges, friction hotspots)
* Top 5 symmetry breaks (ranked)
* Escalations (checklist style) + evidence refs
* “Telemetry gaps” section (what you couldn’t see)

**Escalation rules of thumb (automatic):**

* **Family drift detected** → escalate to `symmetry-hunter`
* **Repeated correction/invariant** → escalate to `autoskill`
* **autoskill proposals rejected repeatedly for same reason** → escalate to `improve-autoskill`
* **cold/duplicate skills cluster** → escalate to `review-skills`

### Minimal “contract” between autoskill and cartographer

Have autoskill emit one summary event at the end:

```json
{
  "ts": "2026-01-31T21:14:07.213Z",
  "event_type": "SKILL_INVOKE_END",
  "actor": {"kind": "agent", "id": "autoskill"},
  "subject": {"kind": "skill", "id": "autoskill"},
  "context": {"work_unit_id": "sprint-2026-w05"},
  "result": {"status": "success"},
  "metrics": {
    "proposals": 3,
    "accepted": 2,
    "rejected": 1,
    "capture_rate_est": 0.67
  },
  "evidence": [{"kind": "artifact", "ref": "repo://.../autoskill-report-2026-w05.md"}],
  "summary": "2 accepted, 1 rejected; rejection reason: missing evidence ref."
}
```

Cartographer uses this as a *selection signal*.

---

## Suggested scheduling snippets (so you can wire it up fast)

### Event-driven pseudo-flow (MCP side)

* On `RETRO_COMPLETE`:

  1. run `/autoskill --window work_unit_id`
  2. run `/cartographer --window work_unit_id --baseline 28d`
  3. post report artifact + escalate events

### Weekly fallback schedule (America/New_York)

* **Fridays @ 5:30pm ET**:

  * `/cartographer --window 7d --baseline 28d --top 5`

If you want, I can also provide:

* a tiny **validator** (what makes an event “well-formed”)
* a **starter tag taxonomy** (domains + friction reasons) that stays small but useful
* a “report-to-ticket” mapping so escalations become actionable tasks automatically

