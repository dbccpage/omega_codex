# Sprint 154 Plan: Wire CosmicTier Routing into Diamond Press

**Status:** Planned (not started — blocked on SAGA-005 completion at Sprint 153)
**Prerequisite:** SAGA-005 complete (Sprint 153 exit). No dependency on SAGA-005 deliverables — this is new scope.
**Sprint branch:** `sprint-154`

## What You Built (inventory)

```
LAYER 1 - Type System (DONE)
  cosmology.py      → CosmicTier enum, model names, latency budgets, temperatures, ACL
  embodiment.py     → Tier → substrate mapping (ollama_local, anthropic_api, vertex_ai)
  woland_gateway.py → $10/day budget tracker, ACL enforcement, cost logging

LAYER 2 - Dispatch (DONE, Anthropic-only)
  types.py             → ExecutionTier(DETERMINISTIC|LOCAL|CLOUD), ModelTier(HAIKU|SONNET|OPUS)
  governor.py          → Routes by: explicit pref → deterministic → parallel → interactive → cloud
  anthropic_executor.py → Semaphore(100), prompt caching, pattern signatures, codification candidates
  deterministic.py     → Tier 1 handler registry (echo, noop registered)
  retry.py             → Exponential backoff + jitter + rate limiter

LAYER 3 - Diamond Press Pipeline (DONE, Anthropic-only)
  diamond_press.py   → EXPAND→PRUNE→COMPRESS→AUDIT loop, PipelineInvokerProtocol
  agent_invoker.py   → PipelineAgentInvoker: loads prompts from Kernel, calls Anthropic
  run_stress_test.py → CLI: --dry-run, --no-run, DIAMOND_PRESS_MODEL env var

LAYER 4 - Ollama Adapters (DONE, not connected)
  _ollama_base.py    → OllamaAdapter: async /api/generate, health check
  hella.py           → T1: qwen:0.5b, 8K tokens, 50ms budget
  behemoth.py        → T2: llama3.2:3b, 3K tokens, 200ms budget

GAP: Layer 3 never calls Layer 1 or Layer 4. Everything goes to Anthropic.
```

## Your Models (no OpenAI)

| CosmicTier | Model | Provider | Cost/1K tokens |
|------------|-------|----------|----------------|
| T1 HELLA | `qwen2.5:0.5b` | Ollama local | $0.00 |
| T2 BEHEMOTH | `llama3.2:latest` | Ollama local | $0.00 |
| T5 WOLAND | `claude-sonnet-4-20250514` | Anthropic | ~$0.003 in / $0.015 out |
| T6 MARGARITA | `gemini-1.5-pro` | Google (if key) | ~$0.00125 in |
| T7 YESHUA | `claude-opus-4-20250514` | Anthropic | ~$0.015 in / $0.075 out |

## What We're Building

### Core requirement: Per-call telemetry

Every Diamond Press phase MUST emit a **PhaseReceipt** containing:
- `model_used` — exact model string (non-hallucinatable, from config)
- `tier` — CosmicTier number
- `provider` — "ollama" | "anthropic" | "gemini"
- `tokens_in` / `tokens_out` — token counts
- `cost_usd` — estimated cost (0.00 for local)
- `latency_ms` — wall-clock time
- `phase` — expand/prune/compress/audit
- `agent` — monkey/jester/sentinel/are

Output in phase_history so you see exactly what ran where and what it cost.

### Phase → Tier default mapping

| Phase | Agent | Default Tier | Model | Why |
|-------|-------|-------------|-------|-----|
| EXPAND | Monkey | T2 BEHEMOTH | `llama3.2:latest` | High entropy generation, free |
| PRUNE | Jester | T5 WOLAND | `claude-sonnet-4-20250514` | Adversarial reasoning needs quality |
| COMPRESS | Sentinel | T2 BEHEMOTH | `llama3.2:latest` | Mechanical compression, free |
| AUDIT | ARE | T5 WOLAND | `claude-sonnet-4-20250514` | Judgment/verification needs quality |

Overridable: `DIAMOND_PRESS_MODEL=llama3.2:latest` forces all local. Per-phase override via config.

## Implementation Steps

### Step 1: Add `PhaseReceipt` dataclass to `diamond_press.py`

**File:** `backend/engines/diamond_press.py`

Replace `PhaseRecord` with richer `PhaseReceipt`:
```python
@dataclass(frozen=True)
class PhaseReceipt:
    """Immutable receipt for a single phase execution. Non-hallucinatable telemetry."""
    iteration: int
    phase: str
    agent: str
    model_used: str          # exact model string from runtime config
    tier: int                # CosmicTier number
    provider: str            # "ollama" | "anthropic" | "gemini" | "deterministic"
    tokens_in: int = 0
    tokens_out: int = 0
    cost_usd: float = 0.0
    latency_ms: int = 0
    output_summary: str = ""
    flags: dict[str, bool] = field(default_factory=dict)
```

Add `phase_tier_map` to `DiamondPressConfig`:
```python
phase_tier_map: dict[str, int] = field(default_factory=lambda: {
    "expand": 2, "prune": 5, "compress": 2, "audit": 5,
})
```

Update `_build_phase_config()` to use `phase_tier_map[phase_name]` instead of hardcoded `2`.

### Step 2: Add Ollama + tier routing to `PipelineAgentInvoker`

**File:** `backend/education/agent_invoker.py`

Add `import os` and constants:
```python
OLLAMA_DEFAULT_BASE_URL = "http://localhost:11434"
```

Add to `__init__`: `ollama_base_url: str | None = None`

Add `_is_ollama_model(model) -> bool`: returns True if `:` in model string.

Add `_call_ollama_chat(system_prompt, user_message, model, timeout) -> str`:
- Sync `httpx.post` to `{base_url}/api/chat`
- Messages: `[{role: system, content: ...}, {role: user, content: ...}]`
- `stream: False`
- Returns `data["message"]["content"]`

Add 2-line branch at top of `_call_agent()`:
```python
if self._is_ollama_model(model):
    return self._call_ollama_chat(system_prompt, user_message, model, timeout)
```

Modify `invoke_phase()` return to include telemetry fields:
```python
output["model_used"] = model_used
output["provider"] = "ollama" if self._is_ollama_model(model_used) else "anthropic"
output["latency_ms"] = elapsed_ms
# tokens from Anthropic response.usage or Ollama eval_count
```

### Step 3: Wire CosmicTier model resolution into `run_stress_test.py`

**File:** `scripts/run_stress_test.py`

When `DIAMOND_PRESS_MODEL` is NOT set, resolve model per-phase from CosmicTier:
```python
from anomalon_kernel.invariant.cosmology import CosmicTier

def tier_to_model(tier_num: int) -> str:
    """Resolve tier number to model string via CosmicTier."""
    ct = CosmicTier(tier_num)
    return ct.model_name  # e.g., "llama3.2:3b", "claude-sonnet-4-20250514"
```

Build `agent_model_map` from `DiamondPressConfig.phase_tier_map`:
```python
# Map phase→agent: expand→monkey, prune→jester, compress→sentinel, audit→are
PHASE_AGENT = {"expand": "monkey", "prune": "jester", "compress": "sentinel", "audit": "are"}

if model_override:
    agent_model_map = {a: model_override for a in PHASE_AGENT.values()}
else:
    agent_model_map = {
        PHASE_AGENT[phase]: tier_to_model(tier)
        for phase, tier in config.phase_tier_map.items()
    }
```

Update phase_history printing to show tier + cost:
```
[1] expand  (monkey)   tier=T2  model='llama3.2:latest'          cost=$0.0000  latency=1200ms
[1] prune   (jester)   tier=T5  model='claude-sonnet-4-20250514' cost=$0.0045  latency=3400ms
[1] compress(sentinel)  tier=T2  model='llama3.2:latest'          cost=$0.0000  latency=890ms
[1] audit   (are)      tier=T5  model='claude-sonnet-4-20250514' cost=$0.0032  latency=2800ms
                                                          TOTAL: $0.0077
```

### Step 4: Update `PhaseRecord` → `PhaseReceipt` in engine loop

**File:** `backend/engines/diamond_press.py`

In the `process()` method, capture telemetry from invoker output:
```python
phase_history.append(PhaseReceipt(
    iteration=iteration,
    phase="expand",
    agent="monkey",
    model_used=str(expand_output.get("model_used", "")),
    tier=self.config.phase_tier_map.get("expand", 2),
    provider=str(expand_output.get("provider", "unknown")),
    tokens_in=int(expand_output.get("tokens_in", 0)),
    tokens_out=int(expand_output.get("tokens_out", 0)),
    cost_usd=float(expand_output.get("cost_usd", 0.0)),
    latency_ms=int(expand_output.get("latency_ms", 0)),
    output_summary=str(expand_output.get("summary", ""))[:200],
    flags=dict(expand_output.get("flags", {})),
))
```

### Step 5: Tests

**File:** `tests/test_pipeline_agent_invoker.py`

New `TestOllamaRouting` class:
- `test_is_ollama_model_detects_colon` — llama3.2:latest, qwen2.5:0.5b → True
- `test_is_ollama_model_rejects_anthropic` — claude-sonnet-4-20250514 → False
- `test_call_agent_routes_to_ollama` — model with `:` calls `_call_ollama_chat`
- `test_call_agent_routes_to_anthropic` — model without `:` calls Anthropic
- `test_invoke_phase_returns_telemetry` — output has model_used, provider, latency_ms

New `TestPhaseReceipt` in diamond press test file:
- `test_phase_receipt_frozen` — immutable
- `test_phase_receipt_cost_zero_for_ollama` — local = $0.00
- `test_phase_tier_map_default` — expand=2, prune=5, compress=2, audit=5

## Files Changed

| File | Change | ~Lines |
|------|--------|--------|
| `backend/engines/diamond_press.py` | PhaseReceipt, phase_tier_map, telemetry capture | ~40 changed |
| `backend/education/agent_invoker.py` | Ollama routing + telemetry fields in output | ~50 new |
| `scripts/run_stress_test.py` | CosmicTier resolution + receipt printing | ~30 changed |
| `tests/test_pipeline_agent_invoker.py` | TestOllamaRouting class | ~50 new |

**Total: ~170 lines across 4 files. No new files.**

## Sprint Placement

| Sprint | Theme |
|--------|-------|
| 150-153 | SAGA-005: Diamond Hardening (headers, test latches, Meta-10) |
| **154** | **THIS: CosmicTier → Diamond Press + PhaseReceipt telemetry** |
| 155 | (future) Governor ↔ Diamond Press convergence + Gemini routing |
| 156 | (future) ComputeWallet budget enforcement + EFF baseline |

## What This Does NOT Change (future work — Sprint 155+)

- `governor.py` — stays as-is. Convergence with Diamond Press is Sprint 155.
- `woland_gateway.py` — budget tracker not wired to Diamond Press yet (Sprint 155: deduct cost_usd per phase).
- Gemini routing — not added yet (Sprint 155: `_call_gemini()` method when key is available).
- ComputeWallet — SAGA-001 future work, Sprint 156.

## Verification

1. `pytest tests/test_pipeline_agent_invoker.py -v`
2. `python scripts/run_stress_test.py 001 --dry-run` — verify receipt format
3. `set DIAMOND_PRESS_MODEL=llama3.2:latest && python scripts/run_stress_test.py 001` — all-local live
4. `python scripts/run_stress_test.py 001` — tiered (local expand + Anthropic audit)
5. Verify phase_history shows tier, model, cost, latency per phase
6. `python scripts/local_ci.py --fix`
