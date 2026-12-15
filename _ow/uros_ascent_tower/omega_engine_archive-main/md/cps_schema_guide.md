--- yaml
title: cps_schema_guide
file_name: cps_schema_guide.md
file_location: ~/anomalon/anomalon_kernel/infrastructure/observability/cps_schema_guide.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# CPS schema field reference

This document explains every field of the CPS JSON so your team knows exactly what the file guarantees. The schema is `cps.schema.json` in this directory.

---

## Top-level fields

### `trace_id` (string)

**Purpose:** Uniquely identifies this execution trace across parallel tests or concurrent runs.

**Guarantee:** Every log event in the trace belongs to the same request or workflow invocation.

---

### `entrypoint` (string)

**Purpose:** Records the exact function/class/method that initiated the flow.

In our wiring this is always:

```text
application/services/orchestrator.py::solve_problem
```

This ensures reproducibility and makes call-path analysis deterministic.

---

### `edges` (array of objects)

The heart of the CPS. Each edge is a transition between two log events.

Example edge:

```json
{
  "from": "meta10.start",
  "to": "meta10.decision",
  "file": "domain/governance/meta10_axioms.py",
  "cls": "Meta10Axioms",
  "fn": "evaluate",
  "step": 1
}
```

| Field | Meaning |
|-------|--------|
| **`from`** | Name of the event emitted at step N |
| **`to`** | Name of the next event at step N+1 |
| **`file`** | Python or Rust file where the *destination* event was emitted |
| **`cls`** | Class name (Python) if applicable |
| **`fn`** | Function or method responsible for the event |
| **`rule_id`** | For kernel rules (e.g. `"Ω006"`) |
| **`event_type`** | Bus event type emitted by the Rust kernel |
| **`step`** | Numeric ordering to keep events deterministic |

This sequence lets you assert the canonical path:

**Meta-10 → Meta-9 → Adapter → Kernel Functor → Kernel Rule → Bus Publish → Adapter Return → App Consume**

---

### `verdict` (object)

Example:

```json
"verdict": {
  "value": "GOO",
  "by_rule": { "Ω006": 1 },
  "by_severity": { "INFO": 1 }
}
```

| Field | Meaning |
|-------|--------|
| **`value`** | Omega verdict: `DIAMOND`, `GOO`, or `COAL` (or `Diamond` from stub) |
| **`by_rule`** | Counts of violations per rule |
| **`by_severity`** | Counts grouped by severity level |

This is what came back from the adapter (Rust `SovereignResult` or stub).

---

### `layer_violations` (array)

**Intended to be empty** when wiring is correct.

If non-empty, events jumped layers (e.g. Application → Kernel directly instead of via Adapter). Used for CI enforcement.

---

### `stray_symbols` (array)

**Intended to be empty** when correct.

Populated if the collector sees events from modules that should not be allowed (e.g. engine code leaking into Python).

---

### `duplicates` (array)

If duplicate edges were seen (e.g. retries), they are listed here. Clean wiring = empty array.

---

### `wiring_ok` (boolean)

**Green/red indicator.**

`true` means:

- All canonical hops appeared, in order (or the stub path when the kernel is not invoked)
- No violations
- Deterministic step ordering

If `false`, CI should fail.

---

## Example of a fully validated CPS (full path with kernel)

```json
{
  "trace_id": "8d1a2a2b-1e0a-4bde-9f0c-8a1e0a6cfe1a",
  "entrypoint": "application/services/orchestrator.py::solve_problem",
  "edges": [
    { "from": "meta10.start", "to": "meta10.decision", "file": "domain/governance/meta10_axioms.py", "cls": "Meta10Axioms", "fn": "evaluate", "step": 1 },
    { "from": "meta10.decision", "to": "meta9.pipeline", "file": "domain/governance/meta9_rules.py", "cls": "Meta9Rules", "fn": "choose_pipeline", "step": 2 },
    { "from": "meta9.pipeline", "to": "adapter.scan.call", "file": "omega_py/bindings.py", "fn": "scan", "step": 3 },
    { "from": "adapter.scan.call", "to": "kernel.scan.enter", "file": "omega_core/src/lib.rs", "fn": "scan", "step": 4 },
    { "from": "kernel.scan.enter", "to": "kernel.functor.U", "file": "omega_core/src/functors/u.rs", "fn": "u_map", "step": 5 },
    { "from": "kernel.functor.U", "to": "kernel.rule.run", "file": "omega_core/src/arrows/omega006.rs", "fn": "run", "step": 6 },
    { "from": "kernel.rule.run", "to": "kernel.bus.publish", "file": "omega_core/src/bus.rs", "fn": "publish", "step": 7 },
    { "from": "kernel.bus.publish", "to": "adapter.scan.return", "file": "omega_py/bindings.py", "fn": "scan", "step": 8 },
    { "from": "adapter.scan.return", "to": "app.consume", "file": "application/services/orchestrator.py", "fn": "consume_result", "step": 9 }
  ],
  "verdict": {
    "value": "GOO",
    "by_rule": { "Ω006": 1 },
    "by_severity": { "INFO": 1 }
  },
  "layer_violations": [],
  "stray_symbols": [],
  "duplicates": [],
  "wiring_ok": true
}
```

Stub runs (no Rust kernel) have fewer edges: meta10.start → meta10.decision → meta9.pipeline → adapter.scan.call → adapter.scan.return → app.consume, and `wiring_ok` is still `true` when that path is detected.
