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
