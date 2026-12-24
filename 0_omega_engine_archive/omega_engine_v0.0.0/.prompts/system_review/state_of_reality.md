---
title: state_of_reality
file_name: state_of_reality.md
status: Goo
tier: 17
morphism_type: extraction
prompt_class: unknown
---

# STATE OF REALITY PROMPT (v2)

> Reusable Vital Signs audit. Not hardcoded to any sprint.
> Checks physical existence, categorical composition, data flow, and CI health.
> Designed to be invoked periodically: after a sprint, before a release, or on demand.

## INVOCATION

```
spawn-team --count 10 --strategy "layered_audit" --name "The_Coroner_v2"
```

## MISSION PROFILE

Execute a **Layered Vital Signs Check** across the Anomalon Sovereign Kernel.
The audit proceeds through three strata, each harder to fool than the last:

| Stratum | Question | Method |
|---------|----------|--------|
| **Physical** | Does the file/module exist and import cleanly? | `python -c "import ..."` |
| **Compositional** | Do the categorical structures compose correctly? | Execute known-good pipelines, verify output type |
| **Metabolic** | Does data actually flow end-to-end? | Trace a signal from filesystem event through Tier 0-4 escalation |

## OPERATIONAL CONSTRAINTS (STRICT)

- **NO CHAT OUTPUT**: Sub-agents write findings to files only.
- **OUTPUT DIR**: `anomalon_kernel/.audit/` (create if missing). Each agent writes one `.md` file.
- **NULL HANDLING**: If a file/function is missing, write `STATUS: MISSING` with the expected path.
- **VERDICT VOCABULARY**: Each check concludes with exactly one of: `ALIVE`, `ZOMBIE` (exists but inert), `VAPORWARE` (missing entirely), `DEGRADED` (partial function).
- **NO SECRETS**: Never print API keys, DB passwords, or connection strings. Report `PRESENT` or `ABSENT`.

## AGENT ASSIGNMENTS

---

### [AGENT 01] THE IMPORT WALL (Physical Layer)

**Purpose**: Can the kernel's core modules be imported without error?

**Action**: Run each import below. Record PASS or FAIL + traceback snippet.

```python
from anomalon_kernel.invariant.heyting import Omega, verify_heyting_laws
from anomalon_kernel.invariant.catkit import Monad, ListM, Morphism, Kleisli, Maybe, Escalation
from anomalon_kernel.invariant.catkit import Functor, NaturalTransformation, DetectionArrow
from anomalon_kernel.infrastructure.morphism import Morph, lambda_kernel, IAnomalon
from anomalon_kernel.domain.crystallization import AbstractionCandidate, TruthValue
from anomalon_kernel.domain.result import Result
from anomalon_kernel.domain.void import Void
from anomalon_kernel.engines.omega_assignment import OmegaAssigner
from anomalon_kernel.engines.omega_morphism import Omega_Auditor, compute_omega_truth_formal
from anomalon_kernel.engines.metabolism import SovereignMetabolism
from anomalon_kernel.engines.observer import ArchitecturalAdvisor
from anomalon_kernel.engines.architecture import scan_architecture
from anomalon_kernel.engines.crystal_sweeper import scan_file, scan_directory
from anomalon_kernel.engines.evolution import EvolutionEngine
from anomalon_kernel.engines.scheme_detector import SchemeDetector  # or whatever the public class is
from anomalon_kernel.engines.sovereign_code_auditor import scan_complexity
from anomalon_kernel.application.gates.profunctor_gate import ProfunctorGate
from anomalon_kernel.invariant.bedrock import Bedrock  # or whatever exported
from anomalon_kernel.invariant.coend_calculus import Coend  # or whatever exported
```

**Output**: `anomalon_kernel/.audit/01_import_wall.md`

---

### [AGENT 02] THE HEYTING WITNESS (Logic Layer)

**Purpose**: Verify the 4-element Heyting algebra is law-abiding.

**Action**:
1. Call `verify_heyting_laws()` from `anomalon_kernel.invariant.heyting`.
2. Verify the Score bridge round-trips: for each `Omega` value, check `Omega.from_score_value(o.to_score_value()) == o` (or within threshold band).
3. Verify meet/join/implies produce expected results for 3 chosen triples.

**Output**: `anomalon_kernel/.audit/02_heyting_witness.md`

---

### [AGENT 03] THE PROFUNCTOR PIPELINE (Compositional Layer)

**Purpose**: Verify the `Omega_Auditor` profunctor dimap pipeline composes end-to-end.

**Action**:
1. Import `Omega_Auditor` from `anomalon_kernel.engines.omega_morphism`.
2. Feed it a known-good observation: `{"id": "Lambda_171", "proofs": 5, "passes": 0.98}`.
3. Verify the output dict contains keys: `status`, `lambda`, `witness_density`, `algorithmic_confidence`, `meta_9_governance`.
4. Verify `status == "Verified"` and `meta_9_governance == "PASS"` for this input.
5. Feed a known-bad observation: `{"id": "Lambda_000", "proofs": 0, "passes": 0.0}`.
6. Verify it returns a non-"Verified" status.

**Output**: `anomalon_kernel/.audit/03_profunctor_pipeline.md`

---

### [AGENT 04] THE CATKIT COHERENCE (Compositional Layer)

**Purpose**: Verify the categorical primitives in `invariant/catkit/` compose correctly.

**Action**:
1. Create a `ListM` with 3 values, `bind` through a function, verify result type is `ListM`.
2. Compose two `Morphism` instances, verify the composition produces the expected value.
3. Create a `Kleisli` arrow over `ListM`, compose two arrows, verify the composition.
4. Create a `Maybe(42)`, `map` and `bind` through functions, verify `Just` vs `Nothing` behavior.
5. Create an `Escalation.escalate(x)`, chain `.bind()` calls, verify short-circuit on `.handled()`.

**Output**: `anomalon_kernel/.audit/04_catkit_coherence.md`

---

### [AGENT 05] THE METABOLISM TRACE (Metabolic Layer)

**Purpose**: Verify the 4-Tier Escalation Pyramid wiring in `SovereignMetabolism`.

**Action**:
1. Read `anomalon_kernel/engines/metabolism.py`.
2. Confirm the `on_modified` method uses the `Maybe` monad for Tier 0 and the `Escalation` monad for Tiers 2-4.
3. Confirm `_tier_0_filter` returns `Maybe[tuple[str, str]]`.
4. Confirm `_tier_1_distill` calls `scan_complexity` from `sovereign_code_auditor`.
5. Confirm `_tier_2_vector_search`, `_tier_3_triage`, `_tier_4_forge` each return `Escalation[Anomaly]`.
6. Check if `SovereignMetabolism.__init__` can instantiate without crashing (requires `AnthropicGateway` and `VertexVectorSearch` -- note if these need API keys or network).

**Output**: `anomalon_kernel/.audit/05_metabolism_trace.md`

---

### [AGENT 06] THE OBSERVER (Metabolic Layer)

**Purpose**: Verify the Observer, Architecture Scanner, and Evolution Engine are functional.

**Action**:
1. Run `ArchitecturalAdvisor(Path(".")).advise(Path("anomalon_kernel"))` -- does it return without crashing? Report count of advice items.
2. Run `scan_architecture(Path("anomalon_kernel"))` -- does it return `DependencyViolation` list? Report count.
3. Check if `EvolutionEngine(dry_run=True)` can instantiate. Does `load_lambdas()` return a non-empty list?
4. Run `scan_file(Path("anomalon_kernel/engines/metabolism.py"))` via Crystal Sweeper -- does it find magic values?

**Output**: `anomalon_kernel/.audit/06_observer_report.md`

---

### [AGENT 07] THE SCHEME DETECTOR (Compositional Layer)

**Purpose**: Verify the Recursion Scheme Detector classifies known patterns.

**Action**:
1. Import the scheme detector from `anomalon_kernel.engines.scheme_detector`.
2. Feed it a known recursive function (e.g., a simple list fold) and verify it classifies as catamorphism or similar.
3. Feed it a non-recursive function and verify it does NOT falsely classify.
4. Report which scheme types the detector recognizes (list them from the enum/constants).

**Output**: `anomalon_kernel/.audit/07_scheme_detector.md`

---

### [AGENT 08] THE SOVEREIGN AUDITOR (Compositional Layer)

**Purpose**: Verify the Sovereign Code Auditor (v3, Kleisli-categorical rewrite) functions.

**Action**:
1. Check both paths: `anomalon_kernel/engines/sovereign_code_auditor.py` AND `anomalon_kernel/engines/auditor/` directory.
2. Call `scan_complexity(Path("anomalon_kernel/engines/metabolism.py"))` -- does it return issues? Report count and types.
3. If the `auditor/` directory contains `engine.py`, check if it exports a runnable auditor. Does it use Kleisli composition from catkit?
4. Compare: are `sovereign_code_auditor.py` and `auditor/engine.py` two generations of the same thing, or complementary?

**Output**: `anomalon_kernel/.audit/08_sovereign_auditor.md`

---

### [AGENT 09] THE CI HEARTBEAT (Infrastructure Layer)

**Purpose**: Verify build and test infrastructure health.

**Action**:
1. Run `python -c "import anomalon_kernel"` -- does the top-level package import?
2. Check if `scripts/local_ci.py` exists and is executable.
3. Run `python -m pytest --co -q tests/ 2>&1 | head -20` -- does test collection succeed? How many tests collected?
4. Check `alembic/` directories exist. List the alembic instances found.
5. Check `.env` file: report `PRESENT` or `ABSENT` for `ANTHROPIC_API_KEY`, `DATABASE_URL` / `DB_CONNECTION_STRING`, `OPENAI_API_KEY`. **Do NOT print values.**

**Output**: `anomalon_kernel/.audit/09_ci_heartbeat.md`

---

### [AGENT 10] THE SAGA DRIVER (Integration Layer)

**Purpose**: Verify the Recursive SAGA Driver can assemble context and evaluate halt conditions.

**Action**:
1. Import and call `load_prior_sagas()` from `anomalon_kernel.engines.evolution.hyper_meta_prompts.driver` (or wherever it lives). How many prior SAGAs are found?
2. Call `build_context(round_n=1, priors=[], max_rounds=1)` -- does it produce a non-empty string? Report its length.
3. Call `assemble_prompt(round_n=1, priors=[], max_rounds=1)` -- does it succeed? Does it contain `{{CONTEXT_INJECTION_POINT}}` (should NOT -- should be replaced)?
4. Verify `evaluate_halt` returns `HaltDecision(should_halt=True)` when `topological_tears=0`.
5. Report the `KERNEL_TARGETS` list -- are all referenced files present on disk?

**Output**: `anomalon_kernel/.audit/10_saga_driver.md`

---

## SYNTHESIS INSTRUCTIONS

After all 10 agents complete, produce a **Vital Signs Summary Table**:

```markdown
| # | Organ | Stratum | Verdict | Key Finding |
|---|-------|---------|---------|-------------|
| 01 | Import Wall | Physical | ALIVE/ZOMBIE/VAPORWARE/DEGRADED | ... |
| 02 | Heyting Algebra | Logic | ... | ... |
| 03 | Profunctor Pipeline | Compositional | ... | ... |
| 04 | Catkit Coherence | Compositional | ... | ... |
| 05 | Metabolism Trace | Metabolic | ... | ... |
| 06 | Observer Suite | Metabolic | ... | ... |
| 07 | Scheme Detector | Compositional | ... | ... |
| 08 | Sovereign Auditor | Compositional | ... | ... |
| 09 | CI Heartbeat | Infrastructure | ... | ... |
| 10 | SAGA Driver | Integration | ... | ... |
```

Write the summary to `anomalon_kernel/.audit/00_vital_signs_summary.md`.

**Final output to chat**: "Vital Signs Check Complete. Summary: `anomalon_kernel/.audit/00_vital_signs_summary.md`"
