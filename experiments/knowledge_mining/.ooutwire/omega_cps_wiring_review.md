--- yaml
title: omega_cps_wiring_review
file_name: omega_cps_wiring_review.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/omega_cps_wiring_review.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Omega / CPS wiring — full review

**Status:** Implemented.  
**Scope:** End-to-end call path from application through Meta-10, Meta-9, adapter, and (stub) kernel, with structured trace logs, a parallel-safe CPS collector, schema validation, and CI-ready checks.

This document is the canonical review of what was built. The design plan remains [omega_wiring_plan_meta10_meta9_kernel.md](omega_wiring_plan_meta10_meta9_kernel.md).

---

## 1. What was built

### 1.1 Call chain (Python path)

A single request flows as follows:

1. **Entrypoint** — `application/omega_entrypoint.py::solve_problem(problem_spec)` (or `application/services/orchestrator.py::solve_problem`, which delegates to the entrypoint). Creates `trace_id`, logs `meta10.start` (step 0).
2. **Meta-10** — `domain/governance/meta10_axioms.py::Meta10Axioms.evaluate(problem_spec, trace_id, step)`. Returns constraints; wrapper logs `meta10.decision` (step 1).
3. **Meta-9** — `domain/governance/meta9_rules.py::Meta9Rules.choose_pipeline(constraints, trace_id, step)`. Returns a ruleset with `materialize(problem_spec)`; wrapper logs `meta9.pipeline` (step 2).
4. **Adapter** — `omega_py/bindings.py::scan(files_or_ir, trace_id, step)`. Logs `adapter.scan.call` (step 3), calls stub or future FFI to `omega_core`, then logs `adapter.scan.return` (step 8) with verdict, by_rule, by_severity.
5. **Consume** — `omega_entrypoint.consume_result(result, trace_id, step)`. Logs `app.consume` (step 9).

Kernel steps 4–7 (`kernel.scan.enter`, `kernel.functor.U`, `kernel.rule.run`, `kernel.bus.publish`) are implemented in `omega_core` (Rust) and appear in CPS only when the Python adapter calls the real FFI; the current adapter uses a stub, so CPS has the stub path (no kernel events).

### 1.2 Thin entrypoint

To avoid pulling the full `application.services` package (and its heavy imports) when only the Omega path is needed, the real logic lives in:

- **`application/omega_entrypoint.py`** — `solve_problem(problem_spec)` and `consume_result(result, trace_id, step)`. Imports only meta10, meta9, and `omega_py.bindings`. Used by the wiring smoke test and by the orchestrator (which delegates to it).

- **`application/services/orchestrator.py`** — `solve_problem` and `consume_result` delegate to `omega_entrypoint`; `WolandOrchestrator` remains for the job-posting flow.

### 1.3 Omega adapter and engine

- **`omega_py/bindings.py`** — `scan(files_or_ir, *, trace_id, step)` logs `adapter.scan.call` / `adapter.scan.return`, calls `_stub_scan` (or future FFI), returns a result holder with `verdict`, `by_rule`, `by_severity`. Legacy `scan_legacy(file_path)` preserved for callers that pass a single path and expect a dict.
- **`omega_py/omega_engine.py`** — Uses `scan_legacy(str(self.root_path))` for `classify()` so existing API remains valid.

### 1.4 CPS collector (parallel-safe)

- **`infrastructure/observability/cps_collector.py`**
  - **Row** dataclass: normalized event row (event, trace_id, step, ts, file, module, cls, fn, verdict, etc.).
  - **\_iter_jsonl(paths)** — streams JSON from one or more JSONL files; skips malformed lines.
  - **\_norm(row)** — requires `event` and `trace_id`; normalizes `step` to int.
  - **\_edges(sorted_rows)** — builds edges between consecutive events; dedupes identical adjacent (from, to, step).
  - **\_verdict_from_rows**, **\_wiring_ok(edges)** — verdict from last `adapter.scan.return`; wiring_ok is true when edge “from” sequence equals full canonical path or stub path (meta10.start → … → adapter.scan.call → adapter.scan.return).
  - **\_atomic_write(path, payload)** — write JSON via temp file + rename.
  - **collect_many(logs_glob, out_dir, only_trace, force, validate_schema)** — expands globs, groups by `trace_id`, sorts each group by (step, ts), writes one CPS per trace; returns (count, list of trace_ids). Optional schema validation after each write.
  - **collect(jsonl_path, out_dir)** — backward-compatible wrapper: calls `collect_many([jsonl_path], ...)` and returns the first written trace_id.
  - **\_validate_schema(cps_path, schema_path)** — validates with jsonschema if available; returns (ok, error_message).
  - **CLI** — argparse: positional `[jsonl_path]` and `[out_dir]`, or **--logs** (one or more globs), **--out**, **--only**, **--no-force**, **--validate SCHEMA**. Exit 0 success, 1 no input, 2 schema failure.

### 1.5 Schema and stand-alone validator

- **`infrastructure/observability/cps.schema.json`** — JSON Schema (draft-07) for CPS: required `trace_id`, `entrypoint`, `edges`, `verdict`, `wiring_ok`; edges have `from`, `to`, `step` (and optional file, cls, fn, rule_id, event_type); verdict has `value`, `by_rule`, `by_severity`; optional arrays `layer_violations`, `stray_symbols`, `duplicates`.
- **`infrastructure/observability/cps_validate.py`** — Stand-alone CLI: **--schema** (required), **--cps** (globs, default `.artifacts/call_path/*.cps.json`). Validates each file via `_validate_schema`; exit 1 if no files, 2 if any fail.

### 1.6 Tests

- **`testing/test_wiring.py`** — End-to-end smoke: configures structlog to write JSONL to a tmp file, imports `omega_entrypoint.solve_problem`, runs `solve_problem(problem)`, runs `collect(log_file, cps_dir)`, asserts first four edges (meta10.start → meta10.decision → meta9.pipeline → adapter.scan.call), adapter.scan.return and app.consume, optional kernel steps, verdict and wiring_ok. Copies the produced CPS to `repo_root/.artifacts/call_path/{trace_id}.cps.json` so other tests can validate it.
- **`testing/test_cps_collector_output.py`** — Validates the latest CPS in `.artifacts/call_path`: schema (via `python -m jsonschema`), required edges and order, step monotonicity, verdict in allowed set, wiring_ok true, no layer_violations or duplicates.
- **`testing/test_cps_schema.py`** — Asserts the latest CPS passes the stand-alone validator (subprocess call to `cps_validate`). Skips when `CPS_VALIDATION=0`.

### 1.7 Pytest glue

- **`testing/conftest.py`**
  - **bind_trace_id** (autouse) — Builds a unique trace string (uuid::worker::nodeid), binds it in structlog contextvars, stores on `request.node._trace_id`, clears on teardown.
  - **pytest_sessionfinish** — Calls `collect_many([".artifacts/logs/**/*.jsonl"], .artifacts/call_path)` so that after a full test run, any logs under `.artifacts/logs` are turned into CPS files (no-op if no such logs).
- **test_wiring** — Structlog config includes `structlog.contextvars.merge_contextvars` so the fixture’s trace_id is merged into log events when present.

### 1.8 Docs and CI

- **`infrastructure/observability/README.md`** — How to run validation locally (collector with --validate, jsonschema, cps_validate), parallel-safe behavior, Makefile targets, GitHub Actions snippet, jq one-liners.
- **`infrastructure/observability/cps_schema_guide.md`** — Field-by-field explanation of the CPS JSON (trace_id, entrypoint, edges, verdict, layer_violations, stray_symbols, duplicates, wiring_ok) and example of a full CPS.
- **Makefile** (repo root) — **cps-validate**: validate latest CPS with jsonschema and jq cleanliness. **cps-collect-validate**: run collector with `--logs ".artifacts/logs/**/*.jsonl"` and `--validate`, then require at least one CPS and run cps_validate.

---

## 2. Key file map

| Path | Role |
|------|------|
| `application/omega_entrypoint.py` | Thin entrypoint: solve_problem, consume_result (meta10 → meta9 → bindings). |
| `application/services/orchestrator.py` | Delegates solve_problem/consume_result to omega_entrypoint; WolandOrchestrator unchanged. |
| `domain/governance/meta10_axioms.py` | Meta10Axioms.evaluate; wrapper logs meta10.decision. |
| `domain/governance/meta9_rules.py` | Meta9Rules.choose_pipeline, SimpleRuleset; wrapper logs meta9.pipeline. |
| `omega_py/bindings.py` | scan(..., trace_id, step); adapter.scan.call/return; stub or FFI. |
| `omega_py/omega_engine.py` | Uses scan_legacy for classify(). |
| `omega_core/src/lib.rs` | kernel.scan.enter (step 4), rule run, bus publish (when FFI used). |
| `omega_core/src/functors/u.rs` | kernel.functor.U (step 5). |
| `infrastructure/observability/cps_collector.py` | Parallel-safe collector; collect_many, collect, _validate_schema, CLI. |
| `infrastructure/observability/cps_validate.py` | Stand-alone schema validator CLI. |
| `infrastructure/observability/cps.schema.json` | JSON Schema for CPS. |
| `infrastructure/observability/README.md` | Local validation, --logs, Make, CI. |
| `infrastructure/observability/cps_schema_guide.md` | CPS field reference. |
| `testing/conftest.py` | bind_trace_id, pytest_sessionfinish collect_many. |
| `testing/test_wiring.py` | E2E smoke: solve_problem → collect → assert edges/verdict. |
| `testing/test_cps_collector_output.py` | Schema, edges, verdict, cleanliness. |
| `testing/test_cps_schema.py` | Latest CPS vs cps_validate. |

---

## 3. Trace events and steps

| Step | Event | Emitter |
|------|--------|---------|
| 0 | meta10.start | omega_entrypoint.solve_problem |
| 1 | meta10.decision | meta10_axioms (wrapper) |
| 2 | meta9.pipeline | meta9_rules (wrapper) |
| 3 | adapter.scan.call | bindings.scan |
| 4 | kernel.scan.enter | omega_core (when FFI wired) |
| 5 | kernel.functor.U | omega_core/functors/u |
| 6 | kernel.rule.run | omega_core |
| 7 | kernel.bus.publish | omega_core/bus |
| 8 | adapter.scan.return | bindings.scan |
| 9 | app.consume | omega_entrypoint.consume_result |

Stub path (current): steps 0, 1, 2, 3, 8, 9. Full path adds 4–7 when the Rust kernel is invoked via FFI.

---

## 4. CPS output shape

Each CPS file (`.artifacts/call_path/<trace_id>.cps.json`) contains:

- **trace_id** — UUID for the run.
- **entrypoint** — `application/services/orchestrator.py::solve_problem`.
- **edges** — Array of { from, to, file, cls, fn, rule_id, event_type, step }.
- **verdict** — { value, by_rule, by_severity } from adapter.scan.return.
- **layer_violations**, **stray_symbols**, **duplicates** — Reserved; currently always [].
- **wiring_ok** — True if the edge “from” sequence matches the full or stub canonical path.

---

## 5. How to run

- **Wiring smoke + CPS checks:**  
  `pytest anomalon_kernel/testing/test_wiring.py anomalon_kernel/testing/test_cps_collector_output.py anomalon_kernel/testing/test_cps_schema.py -v`

- **Collect from logs (parallel-safe):**  
  `python -m anomalon_kernel.infrastructure.observability.cps_collector --logs ".artifacts/logs/**/*.jsonl" --out .artifacts/call_path [--validate path/to/cps.schema.json]`

- **Validate existing CPS:**  
  `python -m anomalon_kernel.infrastructure.observability.cps_validate --schema anomalon_kernel/infrastructure/observability/cps.schema.json --cps ".artifacts/call_path/*.cps.json"`

- **Make:**  
  `make cps-validate` (validate latest CPS); `make cps-collect-validate` (collect from logs then validate all).

---

## 6. Out-of-scope / follow-ups

- **Python → Rust FFI** — Adapter still uses a stub; wiring and CPS are ready for the real `omega_core.scan` when bound.
- **Rust logs in same JSONL** — Kernel events 4–7 appear in CPS only if Rust tracing is written to the same JSONL or merged by the collector; not yet wired.
- **Parallel test logs** — Sessionfinish runs collect_many on `.artifacts/logs/**/*.jsonl`; tests that write logs there (e.g. under `-n auto`) will get one CPS per trace_id.
- **index.json** — Optional index of trace_id → verdict in `.artifacts/call_path` was not added; can be added later for triage.

---

## 7. Canon status

- **IN-SYNC** with the implementation as of this review.  
- For design and trace contract, see [omega_wiring_plan_meta10_meta9_kernel.md](omega_wiring_plan_meta10_meta9_kernel.md).  
- For CPS field semantics, see [../infrastructure/observability/cps_schema_guide.md](../infrastructure/observability/cps_schema_guide.md).
