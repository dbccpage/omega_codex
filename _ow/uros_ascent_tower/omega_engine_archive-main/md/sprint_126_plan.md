# [ARCHIVED] STATUS: COMPLETE
# Verified on: 2026-02-07
# Outcome: Nervous System Activation -- simulation stubs removed, real agent invocation wired, sentinel observations operational.

---

# Sprint 126 Plan: "Nervous System Activation"

## Sprint Goal

Replace simulation stubs with real agent execution and wire the complete event observation pathway from `ExecuteWorkItemHandler` → `PipelineAgentInvoker` → `sentinel.observations`.

**Capacity:** 21 points (5 stories)
**Branch:** `sprint-126`
**Prerequisite:** Sprint 121-0 committed (EventStore wiring), Sprint 122 committed (workflow handlers)

---

## ADR-126-001: Simulation Removal Strategy

**Context:** The Vital Signs Audit (2026-02-07) identified a "Synchronous Masquerade" — code exists but the nervous system (event emission) and wiring (invoker instantiation) are dead. Three simulation methods exist:

| Location | Method | Lines | Current Behavior |
|----------|--------|-------|------------------|
| `backend/engine_lib/engines/development_engine.py` | `_noop_agent()` | 334-344 | Returns `{"simulated": True}` |
| `backend/orchestration/workflow_executor.py` | `_simulate_agent_task()` | 317-337 | Sleeps 0.1s, returns placeholder |
| `backend/education/pipeline.py` | `_simulate_phase_output()` | 278-337 | Generates phase-appropriate test data |

**Decision:** Replace all three with calls to `PipelineAgentInvoker` pattern, which already has:
- Anthropic API integration (lines 190-226 of `agent_invoker.py`)
- Event callback support (lines 269-301)
- Retry logic with exponential backoff
- MCP prompt loading

**Rationale:**
1. `PipelineAgentInvoker` is proven production code (Sprint 114+)
2. Has event emission capability (`event_callback` parameter)
3. Decoupled from orchestrator state (unlike `AgentInvoker`)
4. JSON parsing with fallbacks handles LLM output variance

---

## ADR-126-002: Sentinel Observation Wiring

**Context:** The `ExecuteWorkItemHandler` (uow.py:400) uses `AgentExecutor` which emits agent lifecycle events (`spawn`, `invoke`, `complete`, `despawn`). However, handler-level events are missing:

| Event Type | Current Status | Impact |
|------------|---------------|--------|
| `work_item_execute_start` | NOT EMITTED | Sentinel cannot track work item starts |
| `work_item_executed` | NOT EMITTED | Sentinel cannot track completions |
| `uow_transitioned` | NOT EMITTED | UOW state changes invisible |
| `command_dispatch_start` | NOT EMITTED | Command flow invisible |

**Decision:** Inject `EventSpine` into all UOW handlers and emit observations at:
1. Handler entry (before execution)
2. State transitions (UOW status changes)
3. Handler exit (success or failure)

**Integration Pattern:**
```python
from mcp_servers.agents_mcp.event_spine import get_event_spine, make_event

event = make_event(
    event_type="work_item_execute_start",
    subject_type="work_item",
    subject_id=command.work_item_id,
    severity="INFO",
    details={"uow_id": command.uow_id, "agent_role": agent_role}
)
get_event_spine().emit_fire_and_forget(event)
```

---

## Stories

### STORY-126-001: Remove `_noop_agent` from DevelopmentEngine (5 pts, P0)

**As a** system architect
**I want** `DevelopmentEngine` to invoke real agents instead of returning simulated output
**So that** sprint orchestration produces real artifacts from LLM calls

**Modified files:**
- `backend/engine_lib/engines/development_engine.py` — Replace `_noop_agent`, add invoker
- `backend/engine_lib/engines/__init__.py` — Export changes if needed
- `tests/test_development_engine_core.py` — Update tests for real invocation

**Implementation:**

1. Add `invoker` parameter to `DevelopmentEngine.__init__()`:
```python
def __init__(
    self,
    workflow_path: Path,
    step_handlers: dict[str, StepHandler] | None = None,
    on_event: Callable[[dict], None] | None = None,
    invoker: PipelineAgentInvoker | None = None,  # NEW
):
    self._invoker = invoker or PipelineAgentInvoker(
        event_callback=self._emit_invoker_event
    )
```

2. Replace `_noop_agent()` with real invocation:
```python
# OLD (lines 334-344):
@staticmethod
async def _noop_agent(agent_name: str) -> dict[str, Any]:
    return {"agent": agent_name, "simulated": True}

# NEW:
async def _invoke_agent(self, agent_name: str, context: dict) -> dict[str, Any]:
    config = PhaseConfig(
        phase_id=f"{context.get('phase', 'unknown')}-{agent_name}",
        phase_name=agent_name,
        agent_code=agent_name,
        model_tier=2,
        output_file=f"{agent_name}_output.json",
        description=f"Execute {agent_name} phase",
    )
    return self._invoker.invoke_phase(config, context)
```

3. Update `_execute_parallel()` to use `_invoke_agent()`:
```python
# Line 316: Replace _noop_agent call
tasks.append(asyncio.create_task(self._invoke_agent(agent_name, context)))
```

4. Add event bridge method:
```python
def _emit_invoker_event(self, event_data: dict) -> None:
    """Bridge invoker events to engine's on_event callback."""
    if self._on_event:
        self._on_event({
            "type": "invoker_event",
            "data": event_data,
        })
```

**Acceptance Criteria:**
- [ ] `DevelopmentEngine.__init__` accepts optional `invoker: PipelineAgentInvoker`
- [ ] `_noop_agent()` method removed
- [ ] `_invoke_agent()` method calls `invoker.invoke_phase()`
- [ ] `_execute_parallel()` uses `_invoke_agent()` instead of `_noop_agent()`
- [ ] Event callback bridges invoker events to engine's `on_event`
- [ ] Existing tests updated to mock invoker
- [ ] New tests verify real invocation path (mocked Anthropic)

**Test Requirements:**
- [ ] `tests/test_development_engine_core.py` — 8+ tests
- [ ] Mock `PipelineAgentInvoker` for isolation
- [ ] Verify `invoke_phase()` called with correct `PhaseConfig`
- [ ] Verify event callback receives invoker events
- [ ] Verify parallel execution uses real invocation

---

### STORY-126-002: Remove `_simulate_agent_task` from WorkflowExecutor (3 pts, P0)

**As a** system architect
**I want** `WorkflowExecutor` to invoke real agents via workflow steps
**So that** workflow JSON definitions execute with actual LLM outputs

**Modified files:**
- `backend/orchestration/workflow_executor.py` — Replace `_simulate_agent_task`
- `tests/test_workflow_executor.py` — Update tests

**Implementation:**

1. Add invoker to `WorkflowExecutor.__init__()`:
```python
def __init__(
    self,
    workflow: dict[str, Any],
    step_handlers: dict[str, StepHandler] | None = None,
    invoker: PipelineAgentInvoker | None = None,  # NEW
):
    self._invoker = invoker
```

2. Replace `_simulate_agent_task()` (lines 317-337):
```python
# OLD:
async def _simulate_agent_task(self, agent_name: str, task: str) -> dict:
    await asyncio.sleep(0.1)
    return {"agent": agent_name, "task": task, "result": "simulated"}

# NEW:
async def _execute_agent_task(self, agent_name: str, task: str) -> dict:
    if self._invoker is None:
        raise RuntimeError("No invoker configured for agent execution")

    config = PhaseConfig(
        phase_id=f"workflow-{agent_name}",
        phase_name=task[:50],
        agent_code=agent_name,
        model_tier=2,
        output_file=f"{agent_name}_task.json",
        description=task,
    )
    return self._invoker.invoke_phase(config, {"task": task})
```

**Acceptance Criteria:**
- [ ] `WorkflowExecutor.__init__` accepts optional `invoker`
- [ ] `_simulate_agent_task()` removed
- [ ] `_execute_agent_task()` uses invoker
- [ ] RuntimeError raised if no invoker and agent execution attempted
- [ ] 6+ tests updated/added

---

### STORY-126-003: Wire `ExecuteWorkItemHandler` to Sentinel Observations (5 pts, P0)

**As a** system architect
**I want** `ExecuteWorkItemHandler` to emit observations to `sentinel.observations`
**So that** Sentinel can monitor work item execution in real-time

**Modified files:**
- `mcp_servers/agents_mcp/workflow/handlers/uow.py` — Add event emission
- `tests/test_uow_handlers.py` — Add observation emission tests

**Implementation:**

1. Add observation emission at handler entry (after line 458):
```python
async def handle(self, command: ExecuteWorkItemCommand) -> CommandResult:
    spine = get_event_spine()

    # Emit work item start observation
    start_event = make_event(
        event_type="work_item_execute_start",
        subject_type="work_item",
        subject_id=command.work_item_id,
        severity="INFO",
        details={
            "uow_id": str(command.uow_id),
            "target_agent_id": command.target_agent_id,
        }
    )
    spine.emit_fire_and_forget(start_event)

    # ... existing logic ...
```

2. Add observation emission on UOW state transition (after line 464):
```python
if uow.status == UOWStatus.ASSIGNED:
    await self._uow_service.transition_uow(uow.id, UOWStatus.IN_PROGRESS)

    # Emit UOW transition observation
    transition_event = make_event(
        event_type="uow_transitioned",
        subject_type="sprint",
        subject_id=str(uow.id),
        severity="INFO",
        details={
            "from_status": "ASSIGNED",
            "to_status": "IN_PROGRESS",
            "work_item_id": command.work_item_id,
        }
    )
    spine.emit_fire_and_forget(transition_event)
```

3. Add observation emission on completion (after line 524):
```python
# Emit work item completion observation
complete_event = make_event(
    event_type="work_item_executed",
    subject_type="work_item",
    subject_id=command.work_item_id,
    severity="INFO",
    details={
        "uow_id": str(command.uow_id),
        "success": result.success,
        "duration_ms": int(result.duration_seconds * 1000),
        "tokens_used": result.tokens_used,
    }
)
spine.emit_fire_and_forget(complete_event)
```

4. Add observation emission on error (in exception handler):
```python
except Exception as e:
    error_event = make_event(
        event_type="error",
        subject_type="work_item",
        subject_id=command.work_item_id,
        severity="ALERT",
        details={
            "uow_id": str(command.uow_id),
            "error_type": type(e).__name__,
            "error_message": str(e),
        }
    )
    spine.emit_fire_and_forget(error_event)
    raise
```

**Acceptance Criteria:**
- [ ] `work_item_execute_start` emitted at handler entry
- [ ] `uow_transitioned` emitted on UOW status changes
- [ ] `work_item_executed` emitted on successful completion
- [ ] `error` emitted on execution failure
- [ ] All events use `emit_fire_and_forget()` (non-blocking)
- [ ] Events include correct `subject_type` and `subject_id`
- [ ] 8+ tests verify observation emission

**Test Requirements:**
- [ ] Mock `get_event_spine()` to capture emitted events
- [ ] Verify event structure matches sentinel schema
- [ ] Verify all lifecycle points emit observations
- [ ] Verify error events have ALERT severity

---

### STORY-126-004: Load Workflow from `sprint_planning.json` (5 pts, P1)

**As a** system architect
**I want** `DevelopmentEngine` to load and execute the `sprint_planning.json` workflow
**So that** sprint planning follows the defined 6-step process with real agents

**Modified files:**
- `backend/engine_lib/engines/development_engine.py` — Add workflow loading
- `backend/sdlc/development/engine.py` — Wire to sprint planning workflow
- `tests/test_development_engine_workflow.py` — New test file

**Implementation:**

1. Add workflow loader to DevelopmentEngine:
```python
@classmethod
def from_workflow_file(
    cls,
    workflow_path: Path,
    invoker: PipelineAgentInvoker | None = None,
    on_event: Callable | None = None,
) -> "DevelopmentEngine":
    """Factory method to create engine from workflow JSON."""
    with open(workflow_path) as f:
        workflow = json.load(f)

    return cls(
        workflow=workflow,
        invoker=invoker,
        on_event=on_event,
    )
```

2. Map workflow steps to agent codes:
```python
SPRINT_PLANNING_AGENTS = {
    "orchestrator_activation": "blackrod",
    "planning_agent_analysis": "sprint_planning",
    "sadc_delegation": ["developers", "database", "qa", "security", "devops"],
    "synthesis": "sprint_planning",
    "quality_gate_check": "blackrod",
    "orchestrator_deactivation": "blackrod",
}
```

3. Execute parallel SADC delegation (step 3):
```python
async def _execute_sadc_delegation(self, context: dict) -> dict:
    """Execute 5 SADC agents in parallel."""
    agents = SPRINT_PLANNING_AGENTS["sadc_delegation"]
    tasks = [self._invoke_agent(agent, context) for agent in agents]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    return {
        agent: result for agent, result in zip(agents, results)
        if not isinstance(result, Exception)
    }
```

**Acceptance Criteria:**
- [ ] `from_workflow_file()` factory method loads JSON workflow
- [ ] Agent codes mapped to workflow step names
- [ ] Parallel execution of SADC delegation step
- [ ] Quality gate step invokes `blackrod` for validation
- [ ] 6+ tests for workflow execution path

---

### STORY-126-005: Add Event Spine Integration to `EducationPipeline` (3 pts, P1)

**As a** system architect
**I want** `EducationPipeline` to emit phase events to `sentinel.observations`
**So that** the education content pipeline is observable by Sentinel

**Modified files:**
- `backend/education/pipeline.py` — Add event_store parameter
- `tests/test_pipeline_e2e.py` — Add event emission tests

**Implementation:**

1. Add event_store to `EducationPipelineExecutor.__init__()`:
```python
def __init__(
    self,
    lesson_code: str,
    output_dir: Path,
    section_codes: list[str] | None = None,
    invoker: PipelineAgentInvoker | None = None,
    event_store: EventStoreProtocol | None = None,  # NEW
):
    self._event_store = event_store
    self.invoker = invoker or PipelineAgentInvoker(
        event_callback=self._emit_event  # WIRE THIS
    )
```

2. Add event bridge method:
```python
def _emit_event(self, event_data: dict) -> None:
    """Bridge invoker events to EventStore and Sentinel."""
    # Emit to EventStore
    if self._event_store:
        self._event_store.append(SprintEvent(
            event_type=EventType.PHASE_COMPLETE,
            sprint_id=self.lesson_code,
            phase=event_data.get("phase", "unknown"),
            step_name=event_data.get("config", {}).get("phase_name", ""),
            timestamp=datetime.utcnow(),
            metadata=event_data,
        ))

    # Emit to Sentinel observations
    spine = get_event_spine()
    observation = make_event(
        event_type=event_data.get("type", "invoke"),
        subject_type="pipeline",
        subject_id=self.lesson_code,
        severity="INFO",
        details=event_data,
    )
    spine.emit_fire_and_forget(observation)
```

**Acceptance Criteria:**
- [ ] `EducationPipelineExecutor.__init__` accepts `event_store` parameter
- [ ] Invoker created with `event_callback=self._emit_event`
- [ ] `_emit_event()` bridges to both EventStore and Sentinel
- [ ] All 5 phases emit observations
- [ ] 6+ tests verify event emission

---

## Execution Strategy

```
Batch 0 (Independent, parallel):
  STORY-126-001 (5pts) -- DevelopmentEngine _noop_agent removal
  STORY-126-002 (3pts) -- WorkflowExecutor _simulate_agent_task removal
  STORY-126-005 (3pts) -- EducationPipeline event spine wiring

Batch 1 (Depends on 001):
  STORY-126-004 (5pts) -- Load sprint_planning.json workflow

Batch 2 (Depends on 001, 002):
  STORY-126-003 (5pts) -- ExecuteWorkItemHandler sentinel emission
```

---

## Quality Gates

| Gate | Criteria |
|------|----------|
| Ruff lint | 0 errors on all modified files |
| mypy | 0 errors on all modified files |
| pytest | All tests pass |
| Test count | >= 34 new tests across 5 stories |
| Simulation removal | 0 occurrences of `_noop_agent`, `_simulate_agent_task`, `_simulate_phase_output` |
| Sentinel emission | `sentinel.observations` receives events from all 3 wired components |
| local_ci.py | All jobs pass |

---

## File Inventory

### Modified Files (6)
| File | Story | Change |
|------|-------|--------|
| `backend/engine_lib/engines/development_engine.py` | 001, 004 | Remove simulation, add invoker, load workflow |
| `backend/orchestration/workflow_executor.py` | 002 | Remove simulation, add invoker |
| `mcp_servers/agents_mcp/workflow/handlers/uow.py` | 003 | Add sentinel observation emission |
| `backend/education/pipeline.py` | 005 | Add event_store, wire event callback |
| `tests/test_development_engine_core.py` | 001 | Update for real invocation |
| `tests/test_uow_handlers.py` | 003 | Add observation tests |

### New Files (1)
| File | Story |
|------|-------|
| `tests/test_development_engine_workflow.py` | 004 |

---

## Technical Dependencies

| Component | Dependency | Status |
|-----------|-----------|--------|
| `PipelineAgentInvoker` | `backend/education/agent_invoker.py` | EXISTS (302 lines) |
| `EventSpine` | `mcp_servers/agents_mcp/event_spine.py` | EXISTS (dual-write to DB + JSONL) |
| `sentinel.observations` | `alembic_sdlc/versions/067_sentinel_schema.py` | EXISTS (migration applied) |
| `sprint_planning.json` | `.anomalon/workflows/sprint_planning.json` | EXISTS (176 lines, 6 steps) |
| `PhaseConfig` | `backend/education/phase_config.py` | EXISTS |
| `make_event()` | `mcp_servers/agents_mcp/event_spine.py:179-196` | EXISTS |

---

## Verification

1. Run `python scripts/local_ci.py` — all jobs pass
2. Run `pytest tests/test_development_engine*.py tests/test_workflow_executor.py tests/test_uow_handlers.py tests/test_pipeline_e2e.py -v` — all tests pass
3. Verify no simulation methods remain:
   ```bash
   grep -r "_noop_agent\|_simulate_agent_task\|_simulate_phase_output" backend/ --include="*.py"
   # Should return 0 matches
   ```
4. Query sentinel observations after test run:
   ```sql
   SELECT observation_type, subject_type, count(*)
   FROM sentinel.observations
   WHERE observed_at > now() - interval '1 hour'
   GROUP BY observation_type, subject_type;
   ```
5. Verify workflow loads correctly:
   ```python
   from backend.engine_lib.engines.development_engine import DevelopmentEngine
   engine = DevelopmentEngine.from_workflow_file(
       Path(".anomalon/workflows/sprint_planning.json")
   )
   assert len(engine.workflow["steps"]) == 6
   ```

---

## Vital Signs Remediation Summary

This sprint addresses the "Synchronous Masquerade" findings:

| Component | Before | After |
|-----------|--------|-------|
| **Spark Plug** (Invoker wiring) | Alive | Alive (unchanged) |
| **Nervous System** (Event Spine) | ZOMBIE | **ALIVE** (STORY-003, 005) |
| **Metabolism** (EFF) | Semi-zombie | Semi-zombie (deferred to Sprint 126) |
| **Crystallizer** | Zombie | Zombie (deferred to Sprint 126) |
| **Gates** | Mixed | Mixed (deferred to Sprint 126) |

**Sprint 126 converts the Nervous System from ZOMBIE to ALIVE by:**
1. Removing simulation stubs that bypassed real execution
2. Wiring event callbacks through all execution paths
3. Emitting observations to `sentinel.observations` at all lifecycle points
