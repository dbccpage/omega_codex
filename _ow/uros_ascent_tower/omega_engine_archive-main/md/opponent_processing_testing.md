# Opponent processing: test every step (Monkey, Jester, Cartographer)

**Goal:** Everything we do should be observable and testable through the opponent pipeline: Monkey (expand), Jester (prune), Cartographer (congruence), Sentinel (compress). No step should be "invisible" so we can verify lower-tier LLMs and the system are doing their job.

---

## Principle

From the beginning, the intent was: **every step we take** goes through Monkey, Jester, Cartographer (and Sentinel where applicable). That means:

1. **Monkey** — produces local sections / drafts; we can inspect that it received the right task and produced work (not overclaiming, not solving the whole problem in one go).
2. **Jester** — attacks the draft (Noether, SBE Gate, reductio); we can inspect that it received Monkey output and that it doesn't falsely reject correct reasoning.
3. **Cartographer** — reports congruence (e.g. DB move, schema, manifest); we can assert on congruence score and drift.
4. **Sentinel** — compresses to minimal deterministic form; we can inspect compressed output.

So: **every step we take** should have a test or run that goes through this pipeline (or the relevant subset) and records phase_history / congruence / artifacts.

---

## What to test

### 1. Stress tests (content / math)

- **Script:** `python scripts/run_stress_test.py 001` (or `001 --dry-run`).
- **What it does:** Loads stress test 001 (calculus limits), runs Diamond Press with that as `task_description`, prints phase_history and result.
- **Pass:** Pipeline completes; Monkey expand and Jester prune are in phase_history; final answer (or code) can be compared to expected in the stress test .md.
- **Add more:** Put new stress tests in `.anomalon/sprints/136/stress_tests/` (e.g. `002_*.md`) and run with `run_stress_test.py 002`.

### 2. Kernel prompt service and database movement

Another developer cleaned up the Kernel prompt service and database movement. We should:

- **Review:** Inspect changes in `anomalon_kernel/agents_mcp/` (especially `database.py`, `server.py`, workflow handlers, `workflow_metadata/`, and any orchestration vs sdlc DB split). Confirm:
  - `get_agent_prompt` (Monkey/Jester/Sentinel/ARE prompts) still loads from `.anomalon/agents/` or kernel press.
  - Workflow dispatch and workflow_metadata use the intended DB (sdlc vs orchestration).
  - No regressions in agent_handlers, cartographer_handlers, education_handlers.
- **Test each step:**
  - **Monkey:** Call `get_agent_prompt` for `monkey`; assert prompt contains "Local Sections" and "lambda_latch". (Or run stress test 001 with live invoker.)
  - **Jester:** Call `get_agent_prompt` for `jester`; assert prompt contains "Subobject Classifier" and "Noether". Feed a trivial draft and confirm Jester phase runs (e.g. via Diamond Press or education pipeline).
  - **Cartographer:** After DB migration (137-001), run Cartographer and assert congruence score 1.0 for the move; tests in `tests/` that hit cartographer_core or cartographer_handlers.
- **Database:** Tests that use `get_orchestration_pool()` vs sdlc pool; no cross-DB assumptions broken.

### 3. Pipeline integration tests

- **Diamond Press:** `tests/test_diamond_press.py` — already tests phase order (monkey → jester → sentinel → are). Add or run a test that uses the **real** invoker with stress test 001 question and asserts phase_history has expand/prune with non-empty summaries (optional, can be integration).
- **Education pipeline:** If lessons go through expand (Monkey) and compress (Jester), add a test that runs one lesson through and checks expanded vs compressed output exists and is observable.

### 4. Checklist for "every step we take"

When adding a new feature or flow:

- [ ] Does it invoke an agent (Monkey/Jester/Sentinel)? If yes, is that invocation in phase_history or logs so we can confirm it ran?
- [ ] Does it touch the DB or schema? If yes, does Cartographer (or a test) assert congruence/drift?
- [ ] Can we run a stress test or minimal script that exercises this path end-to-end?

---

## MCP / DB cleanup review (concrete)

1. **Diff or changelog:** Review recent commits under `anomalon_kernel/agents_mcp/` and `backend/` for "database movement" and "MCP server" cleanup.
2. **Entry points:** Confirm these still work and are tested:
   - `handle_get_agent_prompt` (agent_handlers.py)
   - `get_orchestration_pool()` / `get_async_pool()` (database.py)
   - Workflow dispatch → execute_handler → DB (workflow_metadata, workflow_instance)
   - Cartographer handlers and cartographer_core (congruence)
3. **Tests:** Ensure `tests/test_agent_handlers.py`, `tests/test_diamond_press.py`, `tests/test_cartographer*.py` (if any), and workflow tests still pass and, where relevant, assert opponent-processing behavior (e.g. phase order, prompt content, congruence).

---

## Python to call the stress test

Script: scripts/run_stress_test.py
Usage (from repo root):

# Load and print question only (no APIs)

`python scripts/run_stress_test.py 001 --no-run`

# Run Diamond Press with mock invoker (no MCP/Anthropic)

`python scripts/run_stress_test.py 001 --dry-run`

# Run live (needs MCP server + Anthropic API key)

`python scripts/run_stress_test.py 001`

# Load and print question only (no APIs)

`python scripts/run_stress_test.py 001 --no-run`

# Run Diamond Press with mock invoker (no prompt service / Anthropic)

`python scripts/run_stress_test.py 001 --dry-run`

# Run live (needs Kernel prompt service + Anthropic API key, or Kernel in-process fallback)

---

## Where Monkey & friends write their data

**Diamond Press (Monkey → Jester → Sentinel → ARE)** does not persist to disk or database by default:

- **In memory:** `DiamondPressEngine` keeps an **in-memory event store** (`InMemoryEventStore`) and appends phase start/complete events there. The final **phase_history** and **HardenedLambdaResult** (code, quality_score, compression_ratio, audit_report) are returned in the `EngineOutput` and never written by the engine itself.
- **Stress test script:** `run_stress_test.py` receives that result and **prints** phase_history, metadata, and code/answer to **stdout** only. No file or DB write.
- **Persistence (if needed):** To keep runs for later analysis you can: (1) redirect script output to a file, (2) add an optional `--out` to the script to write JSON to a path, or (3) plug in a different event store / result sink in the engine (e.g. DB or file) and keep the current behavior as default.

---

*Document created so we test every step through Monkey, Jester, Cartographer (and Sentinel), and so Kernel/DB cleanup is reviewed and covered by tests.*
