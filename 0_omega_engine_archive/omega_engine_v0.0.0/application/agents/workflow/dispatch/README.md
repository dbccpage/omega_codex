--- yaml
title: dispatch_readme
file_name: README.md
file_location: ~/anomalon/anomalon_kernel/application/agents/workflow/dispatch/README.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Multi-Tier Execution Dispatch

The dispatch module implements a three-tier execution architecture for intelligent task routing:

```
┌─────────────────────────────────────────────────────────────────┐
│                      GovernorAgent                               │
│  Routes requests to appropriate tier based on task type,         │
│  complexity, and execution context                               │
└─────────────────────────────────────────────────────────────────┘
         │                    │                    │
         ▼                    ▼                    ▼
┌─────────────────┐  ┌─────────────────┐  ┌─────────────────┐
│   Tier 1        │  │   Tier 2        │  │   Tier 3        │
│ Deterministic   │  │ Local Claude    │  │ Cloud API       │
│ (Python)        │  │ Code (Task)     │  │ (Anthropic SDK) │
├─────────────────┤  ├─────────────────┤  ├─────────────────┤
│ • Zero LLM cost │  │ • Interactive   │  │ • 1000+ parallel│
│ • Fastest       │  │ • Debugging     │  │ • Best models   │
│ • Codified      │  │ • Complex tasks │  │ • Scalable      │
└─────────────────┘  └─────────────────┘  └─────────────────┘
```

## Quick Start

### Registering a Deterministic Handler (Tier 1)

```python
from mcp_servers.agents_mcp.workflow.dispatch import (
    deterministic_handler,
    ExecutionRequest,
)

@deterministic_handler("parse_json", description="Parse JSON string to dict")
async def parse_json(request: ExecutionRequest) -> dict:
    import json
    return {"parsed": json.loads(request.task_payload["content"])}
```

### Executing a Request

```python
from mcp_servers.agents_mcp.workflow.dispatch import (
    ExecutionRequest,
    get_governor,
)
from uuid import uuid4

# Create request
request = ExecutionRequest(
    uow_id=uuid4(),
    task_type="parse_json",
    task_payload={"content": '{"key": "value"}'},
)

# Route and execute
governor = get_governor()
result = await governor.route_and_execute(request)

print(f"Success: {result.success}")
print(f"Tier used: {result.tier_used}")
print(f"Outcome: {result.outcome}")
```

## Architecture

### ExecutionTier Enum

| Tier | Value | Description | Cost |
|------|-------|-------------|------|
| DETERMINISTIC | `"deterministic"` | Python handlers, zero LLM | Free |
| LOCAL | `"local"` | Claude Code Task tool | Included |
| CLOUD | `"cloud"` | Anthropic API calls | Pay-per-token |

### ModelTier Enum

| Model | Use Case | Task Prefixes |
|-------|----------|---------------|
| HAIKU | Fast, simple tasks | `parse_`, `extract_`, `classify_`, `validate_`, `filter_` |
| SONNET | Balanced (default) | Everything else |
| OPUS | Complex reasoning | `analyze_deep_`, `synthesize_`, `research_`, `design_`, `architect_` |

## GovernorAgent Routing Rules

The governor routes requests based on this decision tree:

1. **Explicit preference** → Honor `preferred_tier` if set
2. **Deterministic handler exists** → Tier 1
3. **High parallel budget (>1)** → Tier 3 (Cloud API)
4. **Interactive context** → Tier 2 (Local Claude)
5. **Default** → Tier 3 with model selected by task prefix

### Routing Decision

```python
decision = governor.route(request)
print(f"Tier: {decision.tier}")
print(f"Model: {decision.model}")
print(f"Reason: {decision.reason}")
```

Possible reasons:
- `explicit_preference`
- `deterministic_handler_available`
- `parallel_execution_required`
- `interactive_context`
- `default_cloud_routing`

## Rate Limiting

### Retry Configuration

```python
from mcp_servers.agents_mcp.workflow.dispatch import RetryConfig

# Built-in presets
aggressive = RetryConfig.aggressive()  # 5 retries, 0.5s base
conservative = RetryConfig.conservative()  # 2 retries, 2.0s base

# Custom config
custom = RetryConfig(
    max_retries=3,
    base_delay_seconds=1.0,
    exponential_base=2.0,
    max_delay_seconds=30.0,
    jitter_fraction=0.1,
)
```

### Rate Limiter

```python
from mcp_servers.agents_mcp.workflow.dispatch import RateLimiter

limiter = RateLimiter(
    requests_per_second=10.0,
    burst_size=20,
)

# Wait for available capacity
await limiter.acquire()
# ... make request ...
```

## Pattern Graduation (Learning Loop)

The dispatch module tracks execution patterns for potential graduation from Tier 3 to Tier 1:

### Pattern Signatures

Each execution computes a SHA256 signature of the task structure:
```python
signature = hash(task_type + sorted_payload_keys)
```

Same task type with same payload structure produces same signature.

### Codification Candidates

Tasks with these prefixes are marked as `codification_candidate=True`:
- `parse_`
- `extract_`
- `classify_`
- `validate_`
- `filter_`

### Graduation Views

Query graduation candidates:
```sql
SELECT * FROM agents.v_graduation_candidates
WHERE graduation_status = 'READY';

SELECT * FROM agents.v_graduation_summary;
```

Graduation status:
- `MONITORING` - <5 occurrences
- `EMERGING` - 5-9 occurrences
- `READY` - 10+ occurrences with >90% success rate

## Batch Execution

Execute multiple requests with automatic tier routing:

```python
requests = [
    ExecutionRequest(uow_id=uuid4(), task_type="parse_json", task_payload={...}),
    ExecutionRequest(uow_id=uuid4(), task_type="analyze_deep_code", task_payload={...}),
    ExecutionRequest(uow_id=uuid4(), task_type="extract_email", task_payload={...}),
]

results = await governor.execute_batch(requests)

# Results maintain order with original requests
for request, result in zip(requests, results, strict=True):
    print(f"{request.task_type}: {result.tier_used}")
```

Batch execution:
- Routes each request independently
- Executes deterministic handlers locally
- Batches cloud requests for efficiency
- Returns results in original order

## ExecutionResult Metrics

Each result includes metrics for tracking:

```python
result = await governor.route_and_execute(request)

metrics = result.to_metrics_dict()
# Returns:
# {
#     "execution_tier": "deterministic",
#     "model_used": None,
#     "tokens_consumed": 0,
#     "execution_time_ms": 15,
#     "pattern_signature": "abc123...",
#     "codification_candidate": True,
# }
```

These metrics are stored in `agents.evaluations_sprints` for BLOB2 tracking.

## Module Structure

```
dispatch/
├── __init__.py          # Public API exports
├── types.py             # ExecutionRequest, ExecutionResult, enums
├── deterministic.py     # Tier 1 executor with handler registry
├── anthropic_executor.py # Tier 3 executor with SDK
├── governor.py          # Routing agent
├── retry.py             # RetryConfig, RateLimiter, backoff
├── execute_handler.py   # Workflow command integration
└── README.md            # This file
```

## Database Schema

Migration 045 adds execution metadata columns:
- `execution_tier` - Which tier executed
- `model_used` - LLM model (haiku/sonnet/opus)
- `tokens_consumed` - Token count for cloud calls
- `execution_time_ms` - Execution duration
- `pattern_signature` - SHA256 for pattern tracking
- `codification_candidate` - Ready for Tier 1 graduation?

Migration 046 creates graduation tracking views.

---

*Patterns graduate. LLMs discover. Code crystallizes.*
*Sprint 028 - Multi-Tier Execution Dispatch*
