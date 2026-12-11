# Omega Engine Operating System Component Design & Architecture (`operating_system`)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This component design document holds only on its declared inspection **terms**: direct read-only inspection of `experiments/pfp/ops/operating_system/`, `experiments/pfp/workflows/wf53_industry_replacement_benchmark/`, `experiments/woland/`, `code/rust/protocol/sandbox/`, `code/rust/protocol/intelligence/`, `code/rust/runtime/symbol_host_runtime/`, `education/anomalon/008_oeos/`, and `C:\Users\a343o\source\repos\anomalon\` (`omega_engine_operating_system/`, `omega_engine/crates_rs/omega_sandbox/`, `omega_engine/crates_rs/omega_intelligence/`, `omega_engine/crates_rs/omega_symbol_game/`). Markdown prose carries zero operational authority.

---

## 1. Component Identity & Three-Source Provenance (AC-1)

**Omega Engine Operating System (`OEOS`)** owns process boundaries, single-seam FFI invocation, zero-socket provider HTTP relay transport, crash-safe `_ic/` intelligence custody routing, and OS sandbox isolation (`AuthorityEffect: None`). OEOS owns process and resource control; it does not author mathematics, evaluator verdicts, terminal states, or action licenses (`OEOS ADR-0001`).

| Source Root | Verified Artifacts on Disk | Role in Phase 1 Mapping |
|---|---|---|
| **`experiments/pfp/`** (`omega_codex_1`) | `experiments/pfp/ops/operating_system/adapters/rust_host/ffi.py`, `experiments/pfp/ops/operating_system/adapters/intelligence_custody/ic_routing.py`, `experiments/pfp/ops/operating_system/adapters/intelligence_custody/intelligence_root.py`, `experiments/pfp/ops/operating_system/adapters/oeos_host.py`, `experiments/pfp/ops/operating_system/adapters/packet_seat.py`, `experiments/pfp/ops/operating_system/adapters/security/key_protectors.py`, `experiments/pfp/ops/operating_system/infrastructure/encrypted_artifact_cas.py`, `experiments/pfp/pfp/ffi.py`, `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md` | Deposited `core_*` Python FFI seam (`core_symbol_game`, `CORE_SYMBOL_GAME_HOST`, `CORE_SYMGAM_HOST`), `_ic/` custody routing (`core.ic.routes.v1`), encrypted CAS, and container/Vercel sandbox harnesses. |
| **`experiments/woland/`** (`omega_codex_1`) | `[NONE_DIRECT]` for a standalone OEOS directory in `experiments/woland/`; cross-referenced via `experiments/woland/05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md` (`omega_sandbox`, `omega_intelligence`, `omega_task_harness`, `omega_context_verify`), `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md` (FFI seam diagram & runtime ownership matrix), and `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` (sandbox and custody seam checks). | Architectural cross-reference mapping `omega_engine_operating_system` FFI seams onto sovereign Rust crates. |
| **Live `omega_codex_1` Rust & Education** | `code/rust/protocol/sandbox/windows.rs`, `code/rust/protocol/sandbox/posix.rs`, `code/rust/protocol/sandbox/lib.rs`, `code/rust/protocol/intelligence/lib.rs`, `code/rust/runtime/symbol_host_runtime/lib.rs`, `education/anomalon/008_oeos/00_index.md`, `education/anomalon/008_oeos/omega_engine_operating_system_subsystem_hub.md` (note: `education/0_anomalon_repo/` [HISTORICAL_PATH_MOVED] was renamed on disk to `education/anomalon/`) | World B live Rust `omega_sandbox` (fail-closed `IsolationUnavailable` on both POSIX and Windows), `omega_intelligence`, `engine_symbol_host_runtime`, and OEOS education hub. |
| **`C:\Users\a343o\source\repos\anomalon\`** (`[EXTERNAL_ANOMALON]`) | `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\rust_host\ffi.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\intelligence_custody\ic_routing.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\intelligence_custody\ic_migration.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\intelligence_custody\intelligence_root.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\research_windows.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\windows_research_runtime.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\windows_research_native.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\src\windows.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\src\posix.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_intelligence\src\lib.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_symbol_game\src\invoke.rs` | World C OEOS runtime (`RustSymbolGameHost`, `RustSandboxHost`, `SymgamHost`), `RUNTIME_REQUEST_SCHEMA_V2` / `RuntimeRequestV1` envelope (`dispatch_runtime_request_v2`, `RuntimeOutcomeV2`, `RuntimeRefusalV1`), Windows Job Object + LPAC research runtime WIP (`WindowsResearchRunner`), and `omega_symbol_game` binary dispatch. |

---

## 2. Single OEOS Process & FFI Seam (`RULE_FFI_SEAM_ISOLATION_001`)

### 2.1 `RustSymbolGameHost`, `RustSandboxHost`, and `SymgamHost`
Both `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\rust_host\ffi.py` (1,671 lines) and `experiments/pfp/ops/operating_system/adapters/rust_host/ffi.py` (1,099 lines) enforce two workspace invariants:
- **`RULE_FFI_SEAM_ISOLATION_001`:** Subprocess FFI crossings live in one dedicated module; callers (`experiments/pfp/pfp/ffi.py`, `C:\Users\a343o\source\repos\anomalon\omega_engine_pfp\ffi.py`, `omega_engine_woland`, `omega_engine_cognitive_operations`) must never spawn native host binaries directly.
- **`RULE_FFI_RESULT_PARITY_001`:** Every boundary crossing returns the railway `Result[T, Refusal]` (`Err(Refusal(...))` for process/timeout/integrity failures; valid native refusals remain `Ok` evidence; zero uncaught tracebacks escape).

`ffi.py` exposes three host classes and strict binary resolution:
1. **`RustSymbolGameHost`:** Spawns `omega_symbol_game` (`OMEGA_SYMBOL_GAME_HOST`) in World C or `core_symbol_game` (`CORE_SYMBOL_GAME_HOST`) in World A. Supports prime modes (`--describe`, `--derive-carrier-manifest`, bare stdin evaluation under `omega-sorted-json-no-float-v1`) and runtime actions (`invoke_runtime`, `invoke_runtime_with_file` under `RUNTIME_REQUEST_SCHEMA` / `RUNTIME_REQUEST_SCHEMA_V2` with `MAX_REQUEST_BYTES = 1_048_576`, `RUNTIME_MAX_REQUEST_BYTES = 65_536`, `WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES = 1_048_576`, `PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES = 12 * 1024 * 1024`, `LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES = 8 * 1024 * 1024 + 4096`).
2. **`SymgamHost`:** Spawns the classifier/detector binary `symgam` (`OMEGA_SYMGAM_HOST` / `CORE_SYMGAM_HOST`) across the same transport without mixing environment overrides (`HOST_BINARY_ENVS`).
3. **`RustSandboxHost`:** Wraps `omega_sandbox` / `omega-sandbox-run` binary invocation under the same railway error mapping.
4. **Why Subprocess Over PyO3:** Keeps `SolveReceipt`, `ReplayedSolve`, `ControlState`, and `StepPermit` isolated inside one Rust process per boundary call and avoids Python C-extension packaging coupling (only two PyO3 libraries exist in World C: `omega_operad_theory_rs` and `omega_mub`).

### 2.2 Zero-Socket `provider_http_file` Relay (`OMEGA_PROVIDER_SECRET_HEADERS`)
Python opens **zero ambient LLM HTTP sockets** in World C (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\infrastructure\providers\http.py`) and World A (`experiments/pfp/ops/adversary/infrastructure/providers/http.py`):
- `http.py::exchange` verifies finite `timeout > 0`, calls `locate_host_binary(None, RustSymbolGameHost.BINARY_NAME)`, passes secret headers **solely** through the child process environment variable `OMEGA_PROVIDER_SECRET_HEADERS` (never on stdin or in request JSON files), and invokes `host.invoke_runtime_with_file("provider_http", payload, file_action="provider_http_file")`.
- Pre-execution host refusals (`HOST_BINARY_NOT_FOUND`, `HOST_REQUEST_NOT_CANONICAL`, `HOST_REQUEST_TOO_LARGE`, `HOST_RUNTIME_REQUEST_INVALID`, `HOST_RUNTIME_REQUEST_TOO_LARGE`, `RUNTIME_REQUEST_TOO_LARGE`) classify as `dispatch="NOT_SENT"`; unsupported runtime actions on stale binaries surface `PROVIDER_RELAY_HOST_STALE`.

---

## 3. Crash-Safe Intelligence Custody Routing (`adapters/intelligence_custody/`)

Both `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\intelligence_custody\ic_routing.py` and `experiments/pfp/ops/operating_system/adapters/intelligence_custody/ic_routing.py` implement versioned `_ic/` storage routing (`omega.ic.routes.v1` / `core.ic.routes.v1`) where activation is a custody binding, not authority:
- **Canonical `_ic` Layout:** `CONTROL = "_ic/odni/migration"`, `HISTORY = "_ic/odni/migrations/oewas007"`, `SNAPSHOT = "_ic/nara/historical/oewas007"`. Legacy `_intelligence/` paths map deterministically via `historical_snapshot_path()`.
- **Pinned Unicode 15.1 Casefolding:** `path_casefold()` loads `ic_casefold_v15_1.json` verified against `CASEFOLD_SHA256 = "9f569ad94b262a0f7143fe7636f79a7df03c53d8c5dc7d030cdbc263fc723946"` with zero ambient fallback (`CASEFOLD_RESOURCE_UNAVAILABLE`).
- **Filesystem Safety (`relative_parts`, `safe_path`):** Rejects backslashes, `.` / `..`, colons, control chars, surrogates, trailing space/dot, Windows reserved device names (`CON`, `PRN`, `AUX`, `NUL`, `COM1`–`COM9`, `LPT1`–`LPT9`), and existing ancestor symlinks/junctions before writing.
- **Rust Counterpart:** `code/rust/protocol/intelligence/lib.rs` and `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_intelligence\src\lib.rs` model the `DigestionState` lifecycle (`Collected` -> `Discharged` / `Blocked` / `Quarantined`), `SealManifestRequest`, and `LegalHold` retention.

---

## 4. `omega_sandbox` Fail-Closed Divergence (`omega_codex_1` vs. `anomalon`)

| Environment | Implementation State (`omega_sandbox`) | Security & Isolation Posture |
|---|---|---|
| **`omega_codex_1` World B** (`code/rust/protocol/sandbox/windows.rs`, `code/rust/protocol/sandbox/posix.rs`) | **Both** `run_posix` and `run_windows` / `run_windows_observed` return `SandboxOutcome::IsolationUnavailable` before spawning any child process (`ISOLATION_UNAVAILABLE`). `verify_stdout_hmac` (`@@RESULT@@`, `TamperedResultRefused`) remains active for attested stdout framing. | **Fail-closed mandatory posture:** `code/rust/protocol/sandbox/windows.rs` (lines 3–8) explicitly documents that Windows Job Objects enforce resource/process-count ceilings under the host user's normal security token and do **not** isolate host filesystem, registry, credentials, or network. |
| **`anomalon` World C** (`C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\src\windows.rs`, `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\adapters\research_windows.py`) | `omega_sandbox/src/posix.rs` returns `IsolationUnavailable`; `omega_sandbox/src/windows.rs` (1,860 lines) implements Win32 Job Objects (`CreateJobObjectW`, `AssignProcessToJobObject`, `CREATE_SUSPENDED`), `CreateRestrictedToken`, and `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`, and `omega_engine_operating_system/adapters/research_windows.py` (`WindowsResearchRunner`) explores Windows LPAC (`windows-lpac-v1`) with SHA-256 pinned stdlib-only Python 3.12 runtimes (`windows_research_runtime.py`). | **Divergence (`P5` / `W-05`):** Until Restricted Token / AppContainer / LPAC, filesystem ACL, handle, and network policies pass full `W-05` security auditing and verification in `omega_codex_1`, World B retains `IsolationUnavailable` (`W-05` Option A), and `experiments/pfp/workflows/wf53_industry_replacement_benchmark/` preserves container (`PFP_SANDBOX=container`) and Vercel (`PFP_SANDBOX=vercel`) harnesses separately. |

### Post-Opposition Seam, Threat-Model & Contract Addendum (`OPP-02`, `OPP-07`, `OPP-11`)

Per [EXTERNAL_OPPOSITION_REVIEW.md](../EXTERNAL_OPPOSITION_REVIEW.md), three OS-boundary issues require explicit tracking in Phase 2:
1. **Multiple FFI Surfaces & Tempfile Latency Hazard (`OPP-07`):** Python-to-Rust crossings currently span **three subprocess/file paths** (`woland_support_file`, `provider_http_file`, and `symbol_host_runtime`) plus two PyO3 libraries (`omega_operad_theory_rs`, `omega_mub`). Large per-call disk tempfiles up to `PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES` (`12 MiB`) carry serialization and cold-spawn latency; Phase 2 includes a direct latency/safety comparison against `daemon.rs` / IPC pooling rather than assuming per-call process spawning scales.
2. **Environment-Variable Secret & Shared Relay Risk (`OPP-02`):** Passing `OMEGA_PROVIDER_SECRET_HEADERS` via child environment exposes credentials within the same user security context and runs inside the same `omega_symbol_game` binary receiving `pfp_answer_schema` packets; moving toward dedicated HTTP-relay isolation (`PFP_ALLOW_SECRET_RELAY` / isolated process handle) is tracked in Phase 2 (`W-05`).
3. **Greenfield `RuntimeRequestV2` / `RuntimeOutcomeV2` Contract Sketch (`OPP-11`, `[MISSING_SOURCE_SYMBOL]`):**

```rust
pub struct RuntimeRequestV2 {
    pub schema: String,          // e.g. "omega.runtime.request.v2"
    pub action: String,          // e.g. "provider_http_file" | "woland_support_file"
    pub request_id: String,
    pub canonical_payload: Vec<u8>,
    pub terms_ref: String,
}

pub enum RuntimeOutcomeV2 {
    Ok { canonical_result: Vec<u8>, receipt_sha256: [u8; 32] },
    Refused(RuntimeRefusalV1),
}

pub struct RuntimeRefusalV1 {
    pub code: String,            // e.g. "HOST_BINARY_NOT_FOUND" | "ISOLATION_UNAVAILABLE"
    pub dispatch_phase: String,  // "PRE_DISPATCH_REFUSED" | "POST_DISPATCH_UNKNOWN"
    pub detail: String,
}
```

---

## 5. Claim Hygiene Summary

1. **What this supports:** Source-verified mapping of OEOS across `experiments/pfp/ops/operating_system/` (World A), `code/rust/protocol/sandbox/` + `code/rust/protocol/intelligence/` + `education/anomalon/008_oeos/` (World B), `experiments/woland/` cross-references (`[NONE_DIRECT]` standalone dir), and `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system/` + `omega_sandbox/` (World C), documenting `RULE_FFI_SEAM_ISOLATION_001`, `provider_http_file` zero-socket HTTP relay, `_ic/` custody routing, and the `omega_codex_1` fail-closed `IsolationUnavailable` posture versus `anomalon` Job Object / LPAC work.
2. **What it does not support:** Runtime execution pass status (`cargo test` / `pytest` not run), security adequacy of Windows Job Objects alone without Restricted Token/AppContainer/ACL/network isolation, or availability of compiled `omega_symbol_game` / `symgam` binaries on disk in `omega_codex_1`.
3. **Narrowest defensible claim:** On the declared inspection **terms**, OEOS centralizes all native subprocess crossings behind one railway-typed FFI adapter and keeps `omega_codex_1`'s OS sandbox fail-closed (`IsolationUnavailable`) until full token/ACL/network containment is verified.
4. **Next test needed:** Execute `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_sandbox -p omega_intelligence` in `omega_codex_1` (confirming `windows_capture` and `hostile_scripts` enforce `IsolationUnavailable` with zero child execution) and verify `ic_routing.py` symlink/junction refusal unit tests.
