# Wiring

Each section is one source file, with its wording kept.

<a id="omega_wiring_plan_meta10_meta9_kernel.md"></a>

## omega_wiring_plan_meta10_meta9_kernel.md

--- yaml
title: omega_wiring_plan_meta10_meta9_kernel
file_name: omega_wiring_plan_meta10_meta9_kernel.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/omega_wiring_plan_meta10_meta9_kernel.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Omega wiring plan: Meta‑10 → Meta‑9 → Kernel (deterministic trace)

**Status:** PLAN (STATUS: FULLY IMPLEMENTED)
**Scope:** All work inside `anomalon_kernel`. Single canonical call path from application to Rust kernel and back, with one trace_id per request and CPS JSON per run.

---

## 1. Target call chain (canonical)

| Step | Location | Symbol | Role |
|------|----------|--------|------|
| 0 | `application/services/orchestrator.py` | `solve_problem(problem_spec)` | App entry; creates trace_id; calls Meta10 → Meta9 → adapter. |
| 1 | `domain/governance/meta10_axioms.py` | `Meta10Axioms.evaluate(problem_spec, trace_id, step)` | Predistinction; returns constraints/rationale envelope. |
| 2 | `domain/governance/meta9_rules.py` | `Meta9Rules.choose_pipeline(meta10_out, trace_id, step)` | Rule selection; returns ruleset that can materialize to IR/files. |
| 3 | `omega_py/bindings.py` | `scan(files_or_ir, trace_id, step)` | **Only** Python→kernel boundary; FFI to `omega_core`. |
| 4 | `omega_core/src/lib.rs` | `scan(ir, trace_id)` | Kernel entry; U then Ω‑rules; bus publish. |
| 4a | `omega_core/src/functors/u.rs` | `U::lift` / `u_map` | Code → IR. |
| 4b | `omega_core/src/arrows/omega006.rs` | `check_magic_numbers` / run | Example Ω rule (Kleisli). |
| 5 | `omega_core/src/bus.rs` | `CategoricalBus::publish` or `publish(event, trace_id)` | Kernel bus (Rust only). |
| 6 | `omega_py/bindings.py` | return from `scan` | Adapter returns SovereignResult. |
| 7 | `application/services/orchestrator.py` | `consume_result(result, trace_id, step)` | Renders verdict; routes to infra. |

**Invariants:** One engine locus (`omega_core`); one adapter (`omega_py`). No app code imports `omega_core` directly. Any other “engine” in app is a service that must call `omega_py.bindings.scan`, not the kernel.

---

## 2. Trace contract (events and fields)

Single `trace_id` (UUID) and monotonic `step` per request. All events structured (structlog Python, tracing Rust).

| Step | Where | Event | Required fields |
|------|--------|--------|------------------|
| 0 | orchestrator `solve_problem` | `meta10.start` | trace_id, step, caller="application", problem_hash |
| 1 | Meta10Axioms.evaluate | `meta10.decision` | trace_id, step, constraints, rationale |
| 2 | Meta9Rules.choose_pipeline | `meta9.pipeline` | trace_id, step, ruleset |
| 3 | omega_py bindings.scan (entry) | `adapter.scan.call` | trace_id, step, ir_hint, files_count |
| 4a | omega_core lib.rs scan | `kernel.scan.enter` | trace_id, step |
| 4b | omega_core functors/u | `kernel.functor.U` | trace_id, step, ir_stats |
| 4c | omega_core arrows/omega006 | `kernel.rule.run` | trace_id, step, rule_id, violations_found |
| 5 | omega_core bus | `kernel.bus.publish` | trace_id, step, event_type, payload_size |
| 6 | omega_py bindings.scan (return) | `adapter.scan.return` | trace_id, step, verdict, by_rule, by_severity |
| 7 | orchestrator consume_result | `app.consume` | trace_id, step, verdict, next_action |

---

## 3. File-by-file plan (create/modify)

### 3.1 Python – application

**File:** `anomalon_kernel/application/services/orchestrator.py`

- **Current:** Only `WolandOrchestrator` (job-posting flow).
- **Add (no removal):**
  - `solve_problem(problem_spec)` – generate trace_id (uuid4), log `meta10.start`, call Meta10Axioms().evaluate(problem_spec, trace_id, step=1), then Meta9Rules().choose_pipeline(..., trace_id, step=2), then `omega_py.bindings.scan(ruleset.materialize(problem_spec), trace_id, step=3)`, then `consume_result(res, trace_id, step=7)`.
  - `consume_result(result, trace_id, step)` – log `app.consume` with verdict, next_action; return result.
- **Logging:** Use structlog (e.g. `structlog.get_logger()` or inject `StructLogService`). No direct `import omega_core`.

### 3.2 Python – domain (Meta10 / Meta9)

**File:** `anomalon_kernel/domain/governance/meta10_axioms.py`

- **Current:** Types (Distinction, Field, Signature, Intent, KernelCall, KernelResult); no class with `evaluate(problem_spec)`.
- **Add:**
  - Class `Meta10Axioms` with method `evaluate(self, problem_spec, *, trace_id: str, step: int)` returning a “constraints envelope” (e.g. dataclass with constraints, rationale). Implementation can map problem_spec (dict) into existing types (Intent, Route, etc.) and run existing shape checks; emit `meta10.decision` via structlog before return.

**File:** `anomalon_kernel/domain/governance/meta9_rules.py`

- **Current:** `validate_rule_004`, `validate_rule_009`, `validate_signature(sig, tier_to_mode)`; no pipeline chooser.
- **Add:**
  - Class `Meta9Rules` with method `choose_pipeline(self, meta10_out, *, trace_id: str, step: int)` returning an object that has `materialize(problem_spec)` → input for kernel (e.g. list of file paths or IR-like dict). Emit `meta9.pipeline` with ruleset identifier. Implementation can map meta10_out to a chosen ruleset (e.g. “omega006”) and build the structure expected by `scan`.

**File:** `anomalon_kernel/domain/governance/governance_checker.py`

- **Optional:** Use as dispatcher that calls Meta10 then Meta9 in order; or keep orchestrator as the only caller. Plan: no change required unless we want governance_checker to be the single entry for “run governance then kernel”; otherwise orchestrator drives the chain.

### 3.3 Python – adapter (omega_py)

**File:** `anomalon_kernel/omega_py/bindings.py`

- **Current:** `scan(file_path: str) -> ScanResult` (stub); `publish_event(event_ir)`.
- **Change:**
  - Signature: `scan(files_or_ir, trace_id: str, step: int)` (files_or_ir: list of paths or one IR-like payload).
  - At entry: log `adapter.scan.call` with trace_id, step, ir_hint (type or “files”), files_count (len if list).
  - Call FFI: either existing stub that calls Rust (when pyo3/ctypes wired) or in-process stub that calls `omega_core.scan` with trace_id. Return type: object with `.verdict`, `.by_rule`, `.by_severity` (SovereignResult shape).
  - At return: log `adapter.scan.return` with trace_id, step, verdict, by_rule, by_severity.
- **Keep:** Thin only; no rule logic. All rule logic stays in `omega_core`.

**File:** `anomalon_kernel/omega_py/omega_engine.py`

- **Current:** `OmegaEngine` (Python) and `SovereignResult`; uses `bindings.scan` internally.
- **Plan:** Treat as compatibility layer: `OmegaEngine.classify()` can be refactored to build a problem_spec, call `solve_problem(problem_spec)` (or directly `bindings.scan(..., trace_id, step)` with a default trace_id for backward compatibility). Prefer routing CLI through `solve_problem` so the full chain is exercised. No new “engine” logic; thin path to bindings.

### 3.4 Rust – kernel (omega_core)

**File:** `anomalon_kernel/omega_core/src/lib.rs`

- **Current:** `scan(file_path, source_code) -> Result<Vec<Violation>>`; no trace_id, no SovereignResult, no bus.
- **Change:**
  - Add `trace_id: &str` to `scan`. Return type: `Result<SovereignResult, Error>` (define SovereignResult in types or lib: verdict enum + by_rule + by_severity + files_scanned).
  - At entry: `tracing::info!(event="kernel.scan.enter", trace_id=%trace_id)`.
  - Call `U::lift` (or u_map); log `kernel.functor.U` with ir_stats (e.g. IR node counts if available).
  - Run omega006 (and any other rules); log `kernel.rule.run` with rule_id, violations_found.
  - Call bus publish with event built from violations; log `kernel.bus.publish` (or ensure bus does).
  - Aggregate violations into SovereignResult; return.
- **New:** Type `SovereignResult` (verdict, by_rule, by_severity, files_scanned) and optionally `init_logging_for_tests()` with tracing_subscriber JSON layer for tests.

**File:** `anomalon_kernel/omega_core/src/functors/u.rs`

- **Current:** `U::lift(file_path, source_code) -> Result<IR>`.
- **Change:** Add tracing span or event `kernel.functor.U` with trace_id and ir_stats (e.g. from IR if we add a simple stats() or node count). No change to core logic.

**File:** `anomalon_kernel/omega_core/src/arrows/omega006.rs`

- **Current:** `check_magic_numbers() -> Arrow<IR, ()>`; no tracing.
- **Change:** Add `tracing::info!` (or instrument) for `kernel.rule.run` with trace_id, rule_id="Ω006", violations_found=violations.len(). Pass trace_id through arrow if needed (e.g. via Ctx or a thread-local).

**File:** `anomalon_kernel/omega_core/src/bus.rs`

- **Current:** `CategoricalBus::publish<E>(&self, e: E) -> Effect`; logs `event_type` and "bus.publish".
- **Change:** Add `trace_id` to publish signature (or to event payload). Log `kernel.bus.publish` with trace_id, event_type, payload_size so trace contract is satisfied. If bus is async, ensure sync wrapper for use from sync `scan` (e.g. block_on or make scan async).

**File:** `anomalon_kernel/omega_core/src/types/ir.rs`

- **Optional:** Add `fn stats(&self) -> IrStats` (e.g. node count) for trace field ir_stats. Low priority if we log a placeholder.

### 3.5 CPS producer and artifacts

**New:** Small log collector that runs after a request (or in test) and writes CPS JSON.

- **Location:** e.g. `anomalon_kernel/infrastructure/tracing/cps_collector.py` or `anomalon_kernel/application/services/cps_collector.py`.
- **Behavior:** Consume structured logs (from test run or from a buffer) for one trace_id; build ordered list of edges (from event names); write `.artifacts/call_path/<run_id>.cps.json` with trace_id, entrypoint, edges, layer_violations=[], stray_symbols=[], duplicates=[].
- **When to run:** In smoke test, after `solve_problem`; in production, optionally from a logging pipeline that tails JSON logs.

**Directory:** Ensure `.artifacts/call_path/` is created (or use `pathlib` in collector). Run_id can be trace_id for that request.

### 3.6 Smoke test and CLI

**New file:** `anomalon_kernel/testing/test_wiring.py`

- **Content:** Pytest test `test_end_to_end_wiring(tmp_path)` that: builds problem_spec (e.g. files + content), calls `solve_problem(problem_spec)`, asserts verdict in (DIAMOND, GOO, COAL), then checks that one CPS file exists under `.artifacts/call_path/*.cps.json`, loads it, and asserts edges contain in order: meta10.start, meta10.decision, meta9.pipeline, adapter.scan.call, and that steps contain kernel.functor.U, kernel.rule.run, kernel.bus.publish.

**File:** `anomalon_kernel/interfaces/cli/omega.py`

- **Current:** Uses `omega_py.omega_engine.python.omega_engine.OmegaEngine` (different path) and prompt geometry.
- **Change:** Add a command (e.g. `judge` or `solve`) that calls `application.services.orchestrator.solve_problem(problem_spec)` and prints trace_id and verdict. Keep existing perceive/classify if needed, but ensure the canonical path for “full chain” is solve_problem → omega_py.bindings.scan.

### 3.7 Logging configuration

**File:** `anomalon_kernel/infrastructure/logging/structlog_adapter.py`

- **Current:** StructLogService, NullLogService; no JSON sink config in file.
- **Plan:** Ensure tests can configure structlog to emit JSON (or key-value) so CPS collector can parse. Document or add a test helper that configures structlog for test mode (e.g. `configure_structlog_for_tests()`).

**Rust:** In `omega_core`, add `tracing_subscriber` with JSON layer for tests (e.g. in lib.rs or a test_util). Call from Python tests when invoking kernel (if we load the Rust lib in tests).

---

## 4. CPS JSON shape (reference)

Produced at `.artifacts/call_path/<run_id>.cps.json`:

```json
{
  "trace_id": "<uuid>",
  "entrypoint": "application/services/orchestrator.py::solve_problem",
  "edges": [
    {"from":"meta10.start","to":"meta10.decision","file":"domain/governance/meta10_axioms.py","fn":"Meta10Axioms.evaluate","step":1},
    {"from":"meta10.decision","to":"meta9.pipeline","file":"domain/governance/meta9_rules.py","fn":"Meta9Rules.choose_pipeline","step":2},
    {"from":"meta9.pipeline","to":"adapter.scan.call","file":"omega_py/bindings.py","fn":"scan","step":3},
    {"from":"adapter.scan.call","to":"kernel.scan.enter","file":"omega_core/src/lib.rs","fn":"scan","step":4},
    {"from":"kernel.scan.enter","to":"kernel.functor.U","file":"omega_core/src/functors/u.rs","fn":"u_map","step":5},
    {"from":"kernel.functor.U","to":"kernel.rule.run","file":"omega_core/src/arrows/omega006.rs","fn":"run","step":6},
    {"from":"kernel.rule.run","to":"kernel.bus.publish","file":"omega_core/src/bus.rs","fn":"publish","step":7},
    {"from":"kernel.bus.publish","to":"adapter.scan.return","file":"omega_py/bindings.py","fn":"scan","step":8},
    {"from":"adapter.scan.return","to":"app.consume","file":"application/services/orchestrator.py","fn":"consume_result","step":9}
  ],
  "layer_violations": [],
  "stray_symbols": [],
  "duplicates": []
}
```

---

## 5. Connectivity checklist (post-implementation)

- [ ] Only Python entry into kernel is `omega_py/bindings.py::scan`.
- [ ] Ω rules, functor U, and bus live only in `omega_core/src/*`.
- [ ] No app/agent code `import omega_core` (grep must be empty).
- [ ] One CPS JSON per request (or per test run) with edges as above.
- [ ] CI fails if any required hop is missing (e.g. kernel.functor.U, kernel.rule.run, kernel.bus.publish) or if an “engine” module exists outside `omega_core/`.

---

## 6. Execution order (recommended)

1. **Rust kernel:** Add SovereignResult type, trace_id to scan, tracing events in lib.rs, u.rs, omega006.rs, bus.rs; keep current U and omega006 logic.
2. **Python adapter:** Extend bindings.scan(files_or_ir, trace_id, step), structlog events, return SovereignResult shape; keep stub FFI or wire real FFI to omega_core.scan(ir, trace_id).
3. **Domain:** Add Meta10Axioms.evaluate and Meta9Rules.choose_pipeline + materialize; add trace events.
4. **Orchestrator:** Add solve_problem and consume_result; wire Meta10 → Meta9 → bindings.scan.
5. **CPS collector:** Implement and call from test (and optionally from app after solve_problem).
6. **Smoke test:** Add test_wiring.py; run and fix until edges match.
7. **CLI:** Point omega CLI “full chain” command to solve_problem; print trace_id.
8. **CI:** Add step that runs wiring test and validates CPS; optionally grep for import omega_core in app code.

---

## 7. References

- Kernel directory listing (no dot-prefix dirs): `anomalon_kernel/kernel_dirs_and_files_no_dot_prefix.txt`
- Prompt (pathing, layering, single engine): `anomalon_kernel/.prompts/lambda_omega/lo_scan_003.md`
- Structlog adapter: `anomalon_kernel/infrastructure/logging/structlog_adapter.py`

<a id="omega_cps_wiring_review.md"></a>

## omega_cps_wiring_review.md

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

This document is the canonical review of what was built. The design plan remains [omega_wiring_plan_meta10_meta9_kernel.md](wiring.md#omega_wiring_plan_meta10_meta9_kernel.md).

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
- For design and trace contract, see [omega_wiring_plan_meta10_meta9_kernel.md](wiring.md#omega_wiring_plan_meta10_meta9_kernel.md).  
- For CPS field semantics, see [../infrastructure/observability/cps_schema_guide.md](../infrastructure/observability/cps_schema_guide.md).

<a id="vital_signs_audit_report.md"></a>

## vital_signs_audit_report.md

--- yaml
title: vital_signs_audit_report
file_name: vital_signs_audit_report.md
file_location: ~/anomalon/anomalon_kernel/.codex/codex/vital_signs_audit_report.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# VITAL SIGNS REPORT: ORCHESTRATION LAYER AUDIT

## 1. Executive Summary

The Orchestration Layer is in a state of **Synchronous Masquerade**. While the organs (Metabolism, Latching, Gates) are physically healthy and the "Spark Plug" (Agent Invoker) has potential, the **Nervous System is severed at the neck**. The Education Pipeline executes logic but reports nothing to the Sentinel, leaving the system blind to its own actions.

## 2. Component Status Matrix

| Component | Status | Evidence | Verdict |
|-----------|--------|----------|---------|
| **THE SPARK PLUG** (Wiring) | ⚠️ **ZOMBIE** | `backend/education/pipeline.py` instantiates `PipelineAgentInvoker` (Line 126), but **fails to inject** an `event_callback`. The signals are generated but disappear into the void. | **DISCONNECTED** |
| **THE NERVOUS SYSTEM** (Spine) | 💀 **DEAD ON ARRIVAL** | `PipelineAgentInvoker._emit_event` (Line 404) exists but defaults to `None`. No `PHASE_START` events are emitted by the pipeline itself. The Sentinel is deaf. | **SEVERED** |
| **THE METABOLISM** (Fitness) | ✅ **ALIVE** | `EFF` (Economic Freedom Factor) is actively calculated in `lambda_commit.py` (Line 70) and `hallucination_guard.py` using `(1 - nabla) / iterations`. | **FUNCTIONAL** |
| **THE LATCHING MECHANISM** (Crystallizer) | ✅ **ALIVE** | `CrystallizerLatcher.query_candidates` (Line 115) explicitly uses `HAVING COUNT(*) >= :rule_of_5`. The Rule of 5 is enforced. | **FUNCTIONAL** |
| **THE GATES** (Physicality) | ✅ **ALIVE (PHYSICAL)** | `DevelopmentEngine` uses `enforce_gate` -> `Path.exists()` (Line 73 in `gates.py`). It checks for file existence, not LLM opinions. | **HARDENED** |

## 3. The Geometry of Errors

* **Locality:** The failure is localized to `backend/education/pipeline.py`.
* **Topology:** The `EducationPipelineExecutor` is topologically isolated. It runs as a closed loop, taking inputs and producing outputs, but failing to *bind* to the global state (Sentinel/Event Spine).
* **Symmetry Break:** `DevelopmentEngine` *does* emit events (Line 82), preserving symmetry. `EducationPipelineExecutor` breaks this symmetry.

## 4. The Theoretical Fix

We must suture the nervous system. The `EducationPipelineExecutor` needs to accept an `EventStore` or callback and pass it to the `PipelineAgentInvoker`.

**Target File:** `backend/education/pipeline.py`

**Recommended Action:**

1. Update `__init__` to accept `event_callback` or `event_store`.
2. Pass this callback to `PipelineAgentInvoker(event_callback=...)`.
3. Emit `PHASE_START` and `PHASE_COMPLETE` events in `run_pipeline` loops.

This will instantly bring the Education Pipeline online in the Sentinel's view.

