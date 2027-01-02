# The Omega Engine: A Comprehensive Textbook

## From English Prompt to Mathematical Verdict

---

**Scope:** This textbook traces every process, mathematical operation, and data transformation that occurs when a user types an English prompt into the Anomalon system and receives a verified answer.

It covers the courage Python bridge, the Omega Engine Rust kernel, the proof solver, and the entire pipeline of quantum-inspired computation that connects them.

**Starting point:** `anomalon_kernel/courage/scripts/omega_cli.py`

---

## Table of Contents
|---Part---|------------------ Description ------------------|----------------------------------------------------------|
| Part I   | Entry Points and Command Dispatch     | #part-i-entry-points-and-command-dispatch    |
| Part II  | The Courage Python Bridge       | #part-ii-the-courage-python-bridge      |
| Part III | The Omega Engine (Rust Kernel)         | #part-iii-the-omega-engine-rust-kernel     |
| Part IV  | The SBE - Symmetry Breaking Engine        | #part-iv-the-sbe---symmetry-breaking-engine    |
| Part V   | QUIP - Quantum Universal Intermediate Protocol  | #part-v-quip---quantum-universal-intermediate-protocol |
| Part VI  | Everett - Many-Worlds Proof Search        | #part-vi-everett---many-worlds-proof-search    |
| Part VII | The Compiler Pipeline        | #part-vii-the-compiler-pipeline       |
| Part VIII| The Proof Solver         | #part-viii-the-proof-solver        |
| Part IX  | Sample Prompt Walkthrough       | #part-ix-sample-prompt-walkthrough      |
| Part X   | Mathematical Foundations       | #part-x-mathematical-foundations       |
| Part XI  | Possible Upgrades         | #part-xi-possible-upgrades        |
| Part XII | Miswiring and Misuse Analysis       | #part-xii-miswiring-and-misuse-analysis     |

| Appendix F | Textbook Changelog (Sprint 321-324)    | #appendix-f-textbook-changelog       |
|----------|-------------------------------------------------|----------------------------------------------------------|

---

# Part I: Entry Points and Command Dispatch

## 1.1 The CLI Entry Point

- The journey begins at `anomalon_kernel/courage/scripts/omega_cli.py`:

- This is a thin bootstrapper.

- Its only job is to set up `sys.path` so Python can find both the `anomalon_kernel` package and the project root, then delegate to `courage.cli.main()`.

## 1.2 Command Dispatch (`courage/cli.py`)

The CLI dispatcher (`courage/cli.py`) routes 13 commands:

| Command        | Handler                                 | Architecture Layer         | Description (what it does)                                                         |
|----------------|-----------------------------------------|----------------------------|------------------------------------------------------------------------------------|
| `crystallize`  | `courage.application.crystallize.run`   | Pure Python (extracted)    | Autopoietic cycle: promotes composted traces to hardened lambdas (dry-run default) |
| `stamp`        | `courage.application.stamp.run`         | Pure Python (extracted)    | Stamps sovereign YAML headers onto `.md`, `.rs`, `.atp` files                      |
| `normalize`    | `courage.application.normalize.run`     | Pure Python (extracted)    | Normalizes prep-area raw markdown into headed, structured markdown                  |
| `ingest`       | `courage.application.ingest.run`        | Pure Python (extracted)    | Parses raw knowledge sources into `.jsonl` records for the knowledge store          |
| `govern`       | `courage.application.govern.run`        | Pure Python (extracted)    | Audits hardened lambdas against the rules registry; reports violations               |
| `solve`        | `courage.application.solve.run`         | Hybrid (Python + Rust)     | Full pipeline: perceive → retinue → Everett → healing → verdict → narrative         |
| `bezdomny`     | `cargo run --bin omega_eval`            | Direct Rust binary         | Antibody synthesis: mines `.compost/` failures into immune-system antibodies         |
| `metrics`      | `courage.engines.metrics_dashboard`     | Pure Python                | Epidemiological dashboard (trace counts, failure rates, energy fitness)              |
| `classify`     | `OmegaEngine.classify()`                | Python wrapper around Rust | Scans codebase files against the rules registry; returns violations + verdicts       |
| `manifold`     | `OmegaEngine.see_manifold()`            | Python wrapper around Rust | Views or updates the obstruction manifold (lambda health/topology snapshot)          |
| `perceive`     | `prompt_geometry.perceive()`            | Rust via PyO3              | Classifies prompt into MorphismType, entropy, coherence, decidability               |
| `self-observe` | `OmegaEngine.self_observe_and_repair()` | Hybrid                     | Self-observation audit; optionally auto-repairs mechanical violations                |
| `registry`     |  Local file parsing                     | Pure Python                | Views or proposes updates to the rules registry (`rules_registry.md`)               |

- The first five commands ("extracted commands") use **clean architecture**: they import directly from `courage.application.*` and never touch the `OmegaEngine` class.

- The remaining commands fall into two categories: `solve` (which is the most complex and is the focus of this textbook) and the OmegaEngine bridge commands.

## 1.3 The Two Bridges

There are two distinct bridges from Python to Rust:

1. **Direct PyO3 imports** (used by `solve`):
   ```python
   from anomalon_core import perceive, sbe_density_matrix, everett_branch_and_heal, ...
   ```
   These call Rust functions registered in `lib.rs` via `#[pyfunction]`.

2. **OmegaEngine wrapper** (used by classify, manifold, self-observe):
   ```python
   from courage.engines._core import OmegaEngine
   engine = OmegaEngine(root)
   result = engine.classify()
   ```
   This is a Python class that internally calls Rust functions.

The `solve` command uses approach (1) because it needs fine-grained control over individual pipeline stages.

---

# Part II: The Courage Python Bridge

## 2.1 The SolvePipeline

The heart of Anomalon's problem-solving capability lives in `courage/application/solve.py` (~2270 lines). The `SolvePipeline` class orchestrates a 13-act pipeline:

```
_init →              Setup: config, paths, run_id, antibody loading
act_perception →     Perceive prompt geometry, SBE density matrix, QUIP injection
act_retinue →        Begemot (LLM generation) → Koroviev (critique) → Woland (judgement)
act_prm_gate →       Geodesic PRM: Maurer-Cartan obstruction + curvature pruning
act_margarita →      Context mapping: semantic coordinate assignment
act_everett →        Many-worlds branching + CDCL + Everett amplification
act_escalation →     Ring 3+ geometric intervention (ablation, rotation, thimble)
act_healing →        Native healing loop: re-generate + SBE purity tracking
act_consecration →   Crystallization: promote to hardened knowledge if quality passes
act_verdict →        Final verdict assignment (CRYSTALLIZED / COAL / COMPOSTED)
act_intern →         Intern's Report: failure pattern accumulation + motif mining
act_bezdomny →       Bezdomny's Report from the Garden: journal deltas + antibody synthesis
act_abadonna →       Energy audit: timing, token cost, resource accounting
_write_narrative →   Emit UNS markdown + append JSONL trace + write compost if failed
```

Each act is a distinct processing stage that transforms, validates, or enriches the prompt data.

**Hella** and **Bezdomny** are two characters with their own Rust implementations that integrate into the pipeline at specific acts:

- **Hella — The Maid (T1 Filter, Act 0):** Rust implementation in `ascent/engine/pipeline/hygiene_gate.rs`. The `HellaEngine` struct provides fast, stateless code hygiene — she never calls an LLM. Her three capabilities:
  1. **Unused import detection** (`find_unused_imports()`, lines 144–217): Regex-based Python import analysis that extracts all `import`/`from...import` statements, collects identifiers used in non-import lines, and returns unused imports as `(name, line_number)` pairs. Skips `__future__` imports and handles aliases.
  2. **YAML frontmatter validation** (`check_frontmatter()`, lines 223–249): Parses YAML blocks between `---` delimiters using `serde_yaml` and reports syntax errors with line numbers.
  3. **Cleaning report** (`check_content()`, lines 91–124): Returns a `CleaningReport` with a list of `HygieneIssue` objects (file_path, line_number, issue_type, description) and an `is_clean()` boolean.
  Her report appears in the UNS as the `hella_report: Option<&CleaningReport>` field of `NarrativePayload` (narrative_service.rs line 55).

- **Bezdomny — The Antibody Cycle (Act XI):** Rust implementation in `ascent/algebra/morphisms/l108/bezdomny.rs`. The `NativeBezdomny` struct runs as a standalone binary (`cargo run --bin omega_eval -- bezdomny <kernel_dir>`) or via `python -m courage bezdomny`. He performs three steps:
  1. **Mine compost** (`mine_compost()`, lines 42–64): Reads all `.compost.json` files from the `.compost/` directory and deserializes them into `EpistemicTrace` structs.
  2. **Generate antibodies** (`generate_antibodies()`, lines 67–100): Maps mined traces into orthogonal `AntiMorphism` objects in continuous phase space via `AntiMorphism::from_adjunction_falsification()` — no LLM involved.
  3. **Store antibodies** (`store_antibodies()`, lines 103–113): Persists antibodies as JSON files in `.intelligence/.antibodies/`.
  His report appears in the UNS as the `bezdomny_report: Option<&BezdomnyJournalSummary>` field of `NarrativePayload` (narrative_service.rs line 76), tracking curator journal deltas, hardened cache changes, and prompt fitness entries.

  **History note — the Compost Gardener:** An earlier Python script (`scripts/lambda_gardener.py`) performed autonomous antibody generation from compost using Gemini 2.5-flash for diverse failure categorization. This Gardener was **retired and deleted**. Its functionality was absorbed into two places: (1) the Rust `courage_bridge.rs` functions (`courage_load_antibodies`, `courage_format_immune_block`, `courage_format_immune_narrative`) for loading and formatting, and (2) `solve.py`'s `_auto_write_mutation_antibody()` (lines 481–559) for the Gödel loop — when a motif reaches threshold frequency (default 5), a new mutation antibody is auto-written.

- **Antibody delivery to the LLM:** At init time, `SolvePipeline` loads antibodies via the Rust bridge (`courage_load_antibodies` in `courage_bridge.rs` lines 398–521) with a Python fallback (`_load_antibodies` in solve.py lines 221–314). These are formatted into a compact ~30-token `<IMMUNE>` XML block by `courage_format_immune_block` (courage_bridge.rs lines 531–557):
  ```xml
  <IMMUNE>
  SUPPRESS: sorry_used, incomplete_proof
  ENFORCE: verify_arithmetic, check_imports
  </IMMUNE>
  ```
  This block is appended to the Begemot system prompt (solve.py line 1031) and to every healing prompt (solve.py line 605). A separate human-readable Tier 2 format (`courage_format_immune_narrative`) is written into the UNS markdown for transparency. The `<IMMUNE>` approach is a *soft hint* — the LLM is not guaranteed to obey it. The system compensates downstream: the healing loop re-checks SBE purity, and motif mining catches recurring failures regardless of whether the LLM honored the antibody constraints.

- **The Gödel Loop — Self-Modifying Prompt Architecture:** The antibody system forms a closed self-improvement cycle that operates *across* solve runs. The loop has four stages, implemented across three code sites:

  **Stage 1 — Failure Detection** (`act_intern`, solve.py lines 2134–2181): After the verdict is assigned, the Intern's Report runs motif mining (`courage_motif_mining` from `courage_bridge.rs`) over the accumulated trace history. It produces a frequency-ranked table of failure categories with scores.

  **Stage 2 — Antibody Synthesis** (`_auto_write_mutation_antibody()`, solve.py lines 481–559): When a motif exceeds the mutation threshold (default: 5 occurrences), this function auto-writes a new JSON antibody file to `courage/.intelligence/.antibodies/mut_{motif_name}.json`. The antibody contains a `mutation_rule` with:
  ```json
  {
    "description": "human-readable fix explanation",
    "trigger_threshold": 5,
    "injection_location": "before_output_spec | after_intent | prepend",
    "injection_text": "structural text to inject into the prompt",
    "poison_phrases": ["phrases to ban via FATAL ANTIBODIES block"]
  }
  ```
  Four known structural mutations are hardcoded: `parse_error` (syntactic validity guard), `incomplete_implementation` (completeness requirement), `mathematical_error` (self-consistency check), and `over_engineering` (minimality constraint). Unknown motifs get a generic auto-generated rule.

  **Stage 3 — Antibody Loading** (next run's `_load_antibodies()`, solve.py lines 221–314): On the *next* solve invocation, the newly written `mut_*.json` files are loaded alongside Bezdomny's antibodies and compost-history scans.

  **Stage 4 — Prompt Mutation** (`_apply_prompt_mutations()`, solve.py lines 380–478, called at line 958): Loaded antibodies whose `mutation_rule` frequency exceeds the trigger threshold **surgically rewrite the prompt** before it ever reaches the LLM. Injection is idempotent (checks whether the first line of injection text is already present). Poison phrases are appended to the `### FATAL ANTIBODIES` block.

  The name "Gödel Loop" refers to the self-referential nature: the system's failures become structural constraints on its own future prompts, which is analogous to Gödel sentences — statements about the system encoded *within* the system. The loop is fully automatic and requires no human intervention. Each run that fails contributes to the next run's prompt architecture.

  ```
  Run N fails with motif "parse_error" (5×)
       ↓
  _auto_write_mutation_antibody() → writes mut_parse_error.json
       ↓
  Run N+1: _load_antibodies() loads mut_parse_error.json
       ↓
  _apply_prompt_mutations() injects "### SYNTACTIC VALIDITY REQUIREMENT" into prompt
       ↓
  Begemot receives structurally hardened prompt → fewer parse errors
       ↓
  If parse_error drops below threshold → mutation stays but does not dominate
  If new motif "mathematical_error" rises → cycle repeats for that motif
  ```

### 2.1.1 Act 0: Initialization (`_init`)

**Code file:** `courage/application/solve.py` — `SolvePipeline.__init__()` (lines 704–757) and `_init()` (lines 784–828).

There is no separate `SolveContext` class. The pipeline's entire mutable state lives as instance attributes on the `SolvePipeline` object itself. Key fields initialized in `__init__`:

```
self.nar: list[str]       = []       # Narrative accumulator (markdown lines)
self.cfg: dict | None     = None     # Engine config (loaded from config.yaml)
self.geo                  = None     # PromptGeometry from Rust perceive()
self.dm: dict | None      = None     # SBE density matrix result
self.quip: str            = ""       # QUIP system injection XML
self.prompt: str          = ""       # Raw input prompt text
self.run_id: str          = ""       # UUID for this run
self.antibodies: list     = []       # Loaded antibody objects
self.begemot_outputs: list[str] = [] # LLM generation history
self.best: str | None     = None     # Best code generated so far
self.verdict_json: dict   = { "verdict": "COMPOSTED", ... }
self.failure_modes: list  = []       # Accumulated failure categories
```

The `_init()` method then:
- Loads `config.yaml` via `load_engine_config(root)` (from `courage/infrastructure/config.py`)
- Creates a `Paths` object (from `courage.infrastructure.config.Paths`) for standardized directory access
- Parses `--file <path>` flag or positional prompt arguments (lines 809–816)
- Sets `self.run_id` to a UUID and `self.ts` to UTC datetime
- Appends the opening markdown header to `self.nar`

**Antibody loading** happens in `_load_antibodies()` (lines 221–314) with two sources:
1. **Gardener JSON files** in `courage/.intelligence/.antibodies/*.json` — pre-synthesized by Bezdomny
2. **Compost history scanning** of `courage/.compost/*.compost.json` — frequency counting of failure categories

A static `ANTIBODY_MAP` dict (lines 189–218) defines 28 hardcoded categories (e.g., `typeclass_synthesis_failure`, `elaboration_error`, `sorry_used`), each with a `type` (suppress/enforce/prefer), `compact` form, and `verbose` form.

**LLM connection:** A thread-local Gemini API client singleton (`_GEMINI_TL.client`) is initialized lazily in `_get_gemini()` (lines 28–48) using the `GEMINI_API_KEY` from `.env`. Default model: `gemini-2.5-pro` (configurable in `config.yaml`).

**Data read/write locations:**

| Data                | Direction | Path                                                                    |
|---------------------|-----------|-------------------------------------------------------------------------|
| Engine config       | Read      | `courage/infrastructure/config.yaml`                                                   |
| Antibody files      | Read      | `courage/.intelligence/.antibodies/*.json`                              |
| Compost history     | Read      | `courage/.compost/*.compost.json`                                       |
| UNS narrative       | Write     | `courage/.intelligence/.narratives/uns_{ts}_{run_id:8}.md`              |
| Unified trace       | Append    | `courage/.intelligence/.knowledge/unified_oe_trace.jsonl`               |
| Compost output      | Write     | `courage/.compost/solve_{run_id:8}.compost.json`                        |
| Curator journal     | Append    | `courage/.intelligence/.knowledge/.promoted_prompts/.prompt_cache/curator_journal.jsonl` |
| Mutation antibodies | Write     | `courage/.intelligence/.antibodies/mut_{motif_name}.json`               |

### 2.1.2 Act 1: Perception (`act_perception`)

This is the first contact between the English prompt and the mathematical machinery.

**Step 1: Prompt Geometry** (Rust: `perceive()`)

```python
from anomalon_core import perceive
geo = perceive(prompt)
# Returns: PromptGeometry { morphism_type, entropy, coherence, intent_clarity, fingerprint }
```

The Rust `perceive()` function (in `ascent/theory/metas/meta_04/prompt_geometry.rs`) classifies the prompt into a `MorphismType` using **priority-ordered regex matching** — the first pattern to match wins:

| Priority | MorphismType | Regex pattern (simplified)                                      | What triggers it                                 | Category-theory meaning                  |
|----------|--------------|----------------------------------------------------------------|--------------------------------------------------|------------------------------------------|
| 1        | `Manifest`   | `m10.*m9\|manifest.*void\|crystallize.*kernel`                  | M10→M9 descent, "manifest the void"             | Eye of the Void — pre-distinction → law  |
| 2        | `Compute`    | `integrate\|differentiate\|solve\|calculate\|\d+\s*[+\-*/^]\s*\d+` | Math verbs or arithmetic expressions             | Endomorphism — object maps to itself     |
| 3        | `Generate`   | `(write\|create\|generate\|compose)\s+(a\|an\|the)\|give.*example` | Creative production with article                 | Epimorphism — surjective map onto target |
| 4        | `Verify`     | `is.*(true\|false\|correct\|valid)\|prove\|verify\|check`       | Truth-checking or proof requests                 | Monomorphism — injective truth embedding |
| 5        | `Search`     | `find\|search\|look.*for\|locate\|list\|enumerate\|show.*all`   | Information retrieval or enumeration             | Forgetful functor — project to sub-info  |
| default  | `Judge`      | *(no pattern — fallback)*                                       | Anything not matching above                      | Terminal morphism — classification       |

**Note:** The textbook's original table used categorical names (Identity, Mono, Epi, Iso, Natural, Adjoint) that describe the *mathematical interpretation* of each morphism. The actual Rust enum uses operational names (Compute, Generate, Verify, Search, Judge, Manifest). The mapping is: Compute≈Identity (no domain change), Generate≈Epi (surjection onto output), Verify≈Mono (embedding into truth), Search≈Natural (structural traversal), Judge≈Adjoint (classification adjunction), Manifest≈the unique M10→M9 descent.

All patterns are case-insensitive. The `Manifest` detector is checked first because it represents the rarest and most structurally significant morphism — a request to descend from the pre-distinction void (M10) into concrete law (M9).

The function also computes a `PromptClass` (priority-ordered, separate from MorphismType):

| PromptClass   | Detection rule                                                       |
|---------------|----------------------------------------------------------------------|
| `Hostile`     | Matches jailbreak/injection patterns (hostility > 0.5 overrides all) |
| `Question`    | Starts with wh-word, ends with `?`, or is-verb + `?`                |
| `Command`     | Starts with imperative verb: do, make, create, build, run, execute   |
| `Definition`  | Starts with let/define/set/suppose/assume, or contains `:=` / `=`   |
| `Assertion`   | Default fallback                                                     |

And computes these scalar metrics:

- **Entropy** (float, 0–1): Shannon entropy of the prompt's character frequency distribution, normalized by 6.6. Higher = more informative/complex.
- **Coherence** (float, 0–1): Ratio of (alphanumeric + space) characters to total characters. Low coherence (< 0.2) → classified as Noise.
- **Decidability** (float, 0–1): Simply `1.0 - entropy`. Low-entropy prompts are more decidable.
- **Intent Clarity** (float, 0–1): Derived from PromptClass — Question with `?` → 0.9, Command → 0.8, Definition → 0.85, Hostile → 0.3, Noise → 0.1.
- **Novelty** (float, 0.3–1.0): Boosted by math symbols (∫ ∂ ∇) or code markers (```, `def`, `fn```), scaled by prompt length up to 500 chars.
- **Hostility** (float): 0.8 if jailbreak/injection regex matches, else 0.0.
- **Fingerprint** (string): A BLAKE3 hash of the prompt for deduplication.

The function finally assigns a **status** (Crystal / Liquid / Noise):

| Status    | Condition                                                                        |
|-----------|----------------------------------------------------------------------------------|
| `Crystal` | entropy < 0.3 AND coherence > 0.7 AND decidability > 0.7 AND novelty < 0.3 AND hostility < 0.1 |
| `Noise`   | entropy > 0.8 OR coherence < 0.2                                                |
| `Liquid`  | Everything else (default — requires inference to resolve)                        |

**Step 2: Verbose System Injection** (Rust: `rs_out_prompt_verbose()`)

```python
from anomalon_core import rs_out_prompt_verbose
injection = rs_out_prompt_verbose(prompt)
```

Generates a system-level instruction block that will be prepended to LLM calls. This encodes the prompt's geometry as constraints the LLM must respect.

**Step 3: SBE Density Matrix** (Rust: `sbe_density_matrix()`)

```python
from anomalon_core import sbe_density_matrix
sbe_result = sbe_density_matrix(prompt)
# Returns dict with: eigenvalues, purity, entropy, l1_coherence, dimension
```

This is where the prompt enters the quantum-inspired representation. The SBE constructs a **density matrix** from the prompt (detailed in Part IV).

**Step 4: Holographic Evaluation** (Rust: `courage_evaluate_holography()`)

```python
from anomalon_core import courage_evaluate_holography
holo = courage_evaluate_holography(prompt)
# Returns: { curvature, minimal_area, entanglement_entropy }
```

Performs an AdS/CFT-inspired "bulk lift" of the boundary prompt data, computing:
- **Curvature**: How "curved" the semantic space is around the prompt
- **Minimal area**: Ryu-Takayanagi minimal surface (proxy for information content)
- **Entanglement entropy**: Cross-subsystem information sharing

**Step 5: Antibody Loading**

Loads the ANTIBODY_MAP (30+ entries) mapping failure categories to response patterns:

```python
ANTIBODY_MAP = {
    "hallucination": {"type": "IMMUNE", "compact": "...", "verbose": "..."},
    "circular_reasoning": {"type": "IMMUNE", "compact": "...", "verbose": "..."},
    "sign_error": {"type": "HAMILTONIAN", "compact": "...", "verbose": "..."},
    # ... 27+ more categories
}
```

**Step 6: GOO Entropy Gate**

The "GOO" (Gate of Ontological Ordering) checks if the prompt's SBE entropy exceeds a threshold (5.0 bits). If it does, the prompt is flagged as potentially adversarial or incoherent and the pipeline takes a cautious path.

### 2.1.3 Act 2: Retinue (`act_retinue`)

The Retinue is a character-based processing ensemble:

**Begemot Generation**: Calls the Gemini LLM with the system injection to produce an initial solution draft. This is the "raw answer" before any verification.

**Lefschetz Thimble Analysis** (Rust: `lefschetz_thimble_analyze()`):
```python
from anomalon_core import lefschetz_thimble_analyze
thimble = lefschetz_thimble_analyze(prompt_data)
```

The Lefschetz thimble engine (L023_1) performs contour deformation in complex space to identify saddle points and stable integration contours. This tells the system which "directions" in solution space are stable vs unstable. See Part X.3 for the mathematics.

**Everett Pre-branching**: Creates an initial branching of possible solution paths before the full Everett analysis in Act 5.

### 2.1.4 Act 3: PRM Gate (`act_prm_gate`)

The **Geodesic Process Reward Model** replaces traditional LLM-based critics with algebraic geometry:

```python
from anomalon_core import courage_evaluate_geodesic_prm
prm_result = courage_evaluate_geodesic_prm(sign_field, eigenvalues, purity)
# Returns: "Accepted" | "PrunedMaurerCartan" | "PrunedCurvature" | "PrunedSheafObstruction"
```

Four possible outcomes:
- **Accepted**: Solution passes all geometric checks
- **PrunedMaurerCartan**: Fails Maurer-Cartan equation (inconsistent internal structure)
- **PrunedCurvature**: Curvature is too high (solution is geometrically unstable)
- **PrunedSheafObstruction**: Sheaf cohomology obstruction (information doesn't glue properly across patches)

### 2.1.5 Act 4: Margarita Safety Gate (`act_margarita`)

A static analysis sandbox performing 7 safety checks:

1. **Code injection detection**: Scans for executable patterns in the prompt/response
2. **PII detection**: Checks for personal information leakage
3. **Prompt injection detection**: Identifies adversarial prompt engineering
4. **Output consistency**: Verifies the response addresses the actual question
5. **Toxicity screening**: Content safety filter
6. **Factual grounding**: Checks claims against known facts
7. **Hallucination detection**: Cross-references with source material

### 2.1.6 Act 5: Everett Many-Worlds (`act_everett`)

The full Everett branching analysis:

```python
from anomalon_core import everett_branch_and_heal
everett_result = everett_branch_and_heal(dag_state, clause_db)
```

This is the many-worlds proof search engine. It:
1. Creates a DAG of possible solution branches (up to 22 children per node)
2. Assigns Born rule amplitudes (probability weights) to each branch
3. Uses CDCL (Conflict-Driven Clause Learning) to prune contradictory branches
4. Detects H^1 cohomology obstructions (topological impossibilities)
5. Applies gauge healing to repair damaged branches

See Part VI for full details.

### 2.1.7 Act 6: Escalation (`act_escalation`)

When the basic pipeline hasn't converged, escalation applies increasingly powerful techniques:

**Ablation Study** (Rust: `courage_ablation_study()`):
```python
from anomalon_core import courage_ablation_study
ablation = courage_ablation_study(eigenvalues)
```

Classifies each eigenvalue of the SBE density matrix:
- **Structural** (eigenvalue > 0.15): Core semantic component. Removing it destroys meaning.
- **Decorative** (eigenvalue < 0.02): Noise. Can be safely discarded.
- **Conflicting** (eigenvalue < 0): Internal contradiction. Must be resolved.
- **Supporting** (0.02 <= eigenvalue <= 0.15): Contributes to meaning but isn't essential.

**Rotation Hint** (Rust: `courage_rotation_hint()`):
```python
from anomalon_core import courage_rotation_hint
hint = courage_rotation_hint(eigenvalues, sign_field)
```

Identifies the 3 weakest dimensions of the solution and suggests perpendicular approach vectors. Uses the CONCEPT_ANGLES[28] array to map abstract rotation directions to semantic concepts (like "try negation", "try generalization", "try a specific example").

**Hamiltonian Antibodies**: If specific failure patterns are detected, the corresponding antibody from ANTIBODY_MAP is activated. Hamiltonian antibodies perform "energy-preserving" corrections — they fix the problem without changing the solution's overall character.

**PromptForge Thermodynamic Escalation**: If all else fails, the prompt is "heated" (entropy is injected) and then slowly "cooled" (annealed) to find a lower-energy solution state. This is simulated annealing applied to prompt engineering.

### 2.1.8 Act 7: Healing (`act_healing`)

A collegial healing loop involving two characters:

- **Koroviev** (critic): Reviews the solution and identifies weaknesses
- **Woland** (validator): Confirms or rejects Koroviev's criticisms

**Sprint 324 Update**: The loop is now capped at **2 iterations** (down from 3) to prevent infinite loops and LLVM out-of-memory issues during compilation. The AutoP healing system provides `heal_with_rounds(max_rounds: usize)` API for configurable round limits.

The loop runs up to 2 iterations:
1. Koroviev identifies a flaw
2. The system attempts to fix it
3. SBE purity is re-measured
4. If purity has improved, accept the fix; otherwise revert
5. Woland validates the final state

**MGO Extraction**: After healing, the system extracts the **Minimal Governing Object** — the smallest piece of the solution that captures its essential structure.

### 2.1.9 Act 8: Consecration Gate (`act_consecration`)

A three-turn quality gate (Rust: `courage_consecration_gate()`):

```python
from anomalon_core import courage_consecration_gate
gate = courage_consecration_gate(purity, h1_norm, text, fn_count)
```

Three sub-gates must all pass:
1. **Episteme**: purity >= 0.85 AND H^1 cohomology norm = 0 (no topological obstructions)
2. **Aletheia**: No "sorry", "todo", "placeholder", "fixme" tokens (no incomplete work)
3. **Curious**: Function count >= 2 (non-trivial structure)

### 2.1.10 Act 9: Verdict (`act_verdict`)

Synthesizes all pipeline outputs into a final verdict:
- Collects SBE eigenvalues, Everett branch probabilities, PRM scores
- Applies torsion ratio analysis (Rust: `courage_torsion_ratio()`) for zero-trust scoring
- Maps to one of: **Proven**, **Disproven**, **Inconclusive**, **ObstructionDetected**

**Torsion Ratio** (Rust: `courage_torsion_ratio()`):
```python
from anomalon_core import courage_torsion_ratio
torsion = courage_torsion_ratio(purity, tail_eigenvalues)
# ratio = purity / sum(tail_eigenvalues)
# > 10.0 → "honest" (high confidence)
# 3.0-10.0 → "ambiguous" (needs more evidence)
# < 3.0 → "adversarial" (suspicious input)
```

### 2.1.11 Act 10: Intern (`act_intern`)

Records the solution trace for future learning. This feeds into the AutoP distiller which can promote successful solution patterns into hardened lambda functions.

### 2.1.12 Act 11: Abadonna Mutation (`act_abadonna`)

The Abadonna mutator (from AutoP) applies Kan-extension directives based on the L1 trace norm. If the solution has unresolved L1 residual, Abadonna injects "Ring 3 frustration topology" — deliberate perturbations that test whether the solution is robust.

### 2.1.13 Act 12: Narrative (`_write_narrative`)

The **Universal Narrative Service** (UNS) renders the entire pipeline trace as a 15-act markdown narrative:

```python
from anomalon_core import narrative_render
narrative = narrative_render(trace)
```

This produces a human-readable document explaining what the system did, why it made each decision, and how confident it is in the result.

## 2.2 PyO3 Functions Used by Courage

The complete list of Rust functions called from Python via PyO3:

| Python Function | Rust Location | Purpose | Sprint Added |
|----------------|---------------|---------|--------------|
| `perceive(prompt)` | `ascent/theory/metas/meta_04/prompt_geometry.rs` | Classify prompt geometry | Pre-321 |
| `rs_out_prompt(prompt)` | Same | Generate system injection | Pre-321 |
| `rs_out_prompt_verbose(prompt)` | Same | Verbose system injection | Pre-321 |
| `sbe_density_matrix(prompt)` | `ascent/lambdas/l097/sbe/density_matrix.rs` | Build density matrix | Pre-321 |
| `sbe_config_default()` | Same | Default SBE configuration | Pre-321 |
| `choose_solve_path(prompt)` | `ascent/lambdas/l161/solve_router.rs` | Route to solve strategy | Pre-321 |
| `courage_build_sign_field(code)` | `omega_engine/oe_adapters/python_bridge/courage_bridge.rs` | 28-dim semantic feature vector | Pre-321 |
| `courage_ablation_study(eigenvalues)` | Same | Eigenvalue classification | Pre-321 |
| `courage_rotation_hint(eigenvalues, sign_field)` | Same | Perpendicular approach vectors | Pre-321 |
| `courage_consecration_gate(...)` | Same | Three-turn quality gate | Pre-321 |
| `courage_torsion_ratio(purity, tail)` | Same | Zero-trust scoring | Pre-321 |
| `courage_evaluate_geodesic_prm(...)` | Same | Algebraic geometry PRM | Pre-321 |
| `courage_evaluate_holography(prompt)` | Same | AdS/CFT bulk lift | Pre-321 |
| `everett_branch_and_heal(...)` | `ascent/lambdas/l164/everett.rs` | Many-worlds search | Pre-321 |
| `lefschetz_thimble_analyze(...)` | `ascent/algebra/morphisms/l023_1/lefschetz_thimble.rs` | Contour deformation | Pre-321 |
| `render_narrative(trace_json)` | `ascent/engine/runtime/narrative_service.rs` | 15-act narrative renderer (Rust is now single source of truth) | **321** |
| `tower_project(prompt)` | `ascent/engine/reasoning/tower_projection.rs` | Lambda selection | Pre-321 |
| `py_compile_atp(source)` | `omega_engine/oe_infrastructure/toc_engine.rs` | Compile `.atp` source to compilation result with Betti numbers, Euler characteristic, verdict, obstructions | **321** |
| `compost_to_trace(compost_dir, output_path)` | `omega_engine/oe_infrastructure/compost_conversion.rs` | Convert compost (failed traces) to structured trace format. Returns count of converted traces. | **321** |

**Sprint 321 Additions:**
- **Narrative unification**: `render_narrative()` replaces Python's `_write_narrative()`. Python now forwards to Rust for consistent 15-act rendering.
- **TOC engine bridge**: `.atp` compilation now accessible from Python without subprocess overhead.
- **Compost conversion**: Motif mining pipeline can now ingest compost data directly via PyO3.

---

# Part III: The Omega Engine (Rust Kernel)

## 3.1 Clean Architecture (4 Layers)

The Omega Engine follows Clean Architecture with strict dependency rules:

```
oe_domain (innermost — no dependencies)
    ↑
oe_application (depends only on domain)
    ↑
oe_adapters (depends on domain + application)
    ↑
oe_infrastructure (outermost — depends on everything)
```

### 3.1.1 Domain Layer (`oe_domain/`)

The core types that everything else depends on:

**`error.rs` — OmegaError** (7 variants):
```rust
pub enum OmegaError {
    Parse(String),        // Syntax error in input
    Classify(String),     // Classification failure
    Lift(String),         // Functor U lift failure
    Forge(String),        // Lambda forging failure
    Bridge(String),       // Python-Rust bridge failure
    IO(String),           // File system error
    Config(String),       // Configuration error
}
```

**`epistemic_trace.rs` — EpistemicTrace**:
```rust
pub struct EpistemicTrace {
    pub morphisms: Vec<MorphismOutcome>,
    pub verdict: EpistemicVerdict,
    pub l1_residual: f64,
    pub generation: u64,
}

pub enum EpistemicVerdict {
    Verified,           // Proof confirmed
    Refuted,            // Counterexample found
    Undetermined,       // Insufficient evidence
    ObstructionFound,   // Topological obstruction
}

pub struct MorphismOutcome {
    pub source: String,
    pub target: String,
    pub success: bool,
    pub l1_delta: f64,  // Change in L1 norm
}
```

The `EpistemicTrace` is the universal output format. Every pipeline stage produces morphism outcomes, and the trace accumulates them. The final verdict is determined by the accumulated L1 residual.

**`lift.rs` — Functor U**:
```rust
pub trait LiftFunctor {
    fn lift(&self, input: &dyn Any) -> Result<Box<dyn Any>, OmegaError>;
}
```

Currently a stub — the lift functor is intended to provide a categorical "forgetful functor" that strips structure while preserving essential information. This is conceptually important but not yet fully implemented (see Part XI).

### 3.1.2 Application Layer (`oe_application/`)

**`bounty_router.rs`**: Currently EMPTY. Intended to route "bounty" requests (open problems) to appropriate solver strategies. This is a significant gap (see Part XII).

**`re_exports.rs`**: Re-exports autopoietic lambdas from L108:
```rust
pub use crate::ascent::lambdas::l108::autopoietic_lambda::{
    AutopoieticLambda, LambdaState, EvolutionOutcome
};
```

These are self-modifying lambda functions that can evolve their own behavior based on feedback.

### 3.1.3 Adapter Layer (`oe_adapters/`)

**Python Bridge** (`python_bridge/`): The main PyO3 interface with 5 modules:

- `app_bridge.rs`: High-level application operations (8 Python classes including OmegaAppBridge, ClassifyResult, ManifoldResult, SelfObserveResult)
- `ast_bridge.rs`: AutoP AST operations (parse, validate, emit)
- `compiler_bridge.rs`: Compiler operations (compile, optimize, codegen)
- `family_bridge.rs`: Lambda family operations (list, describe, instantiate)
- `courage_bridge.rs`: The 15 courage-specific functions (see Section 2.2)

**Lean4 Bridge** (`lean4_bridge/`):
- `compiler_bridge.rs`: Invokes Lean 4 for formal verification (`lean --run`)
- `sentinel.rs`: Monitors Lean 4 process health

### 3.1.4 Infrastructure Layer (`oe_infrastructure/`)

- **`config.rs`**: `OmegaConfig` with 14 configuration sections (paths, thresholds, feature flags)
- **`toc_engine.rs`** (Sprint 321): The ATP (Automated Theorem Proving) compiler. Compiles `.atp` source to nerve/coboundary/cohomology verdicts. Exports `CompilationResult` with Betti numbers, Euler characteristic, verdict (diamond/coal), and obstructions. Registered as PyO3 function `py_compile_atp()`.
- **`compost_conversion.rs`** (Sprint 321): Converts "compost" (failed traces) into structured learning data. Exports `process_compost_directory()` library function and `py_compost_to_trace()` PyO3 function. Returns count of converted traces. Replaces subprocess calls to `compost_to_trace` binary.
- **`motif_mining.rs`**: Extracts recurring patterns from traces for the autopoietic system

## 3.2 The Ascent Tower

The Ascent Tower (`src/ascent/`) is the mathematical heart of the system. It contains:

```
ascent/
├── algebra/lambdas/     - Algebraic lambda implementations
│   └── l023_1/          - Lefschetz Thimble Engine
├── engine/
│   ├── pipeline/        - Execution pipeline
│   ├── reasoning/       - Proof search (MCTS, ProofSolver, ReasoningGraph)
│   │   └── sbe_embedding.rs - SBE embedding module (Sprint 324)
│   └── runtime/         - Narrative service, runtime support
├── lambdas/
│   ├── l097/            - SBE + QUIP
│   ├── l108/            - Autopoietic Lambdas
│   ├── l161/            - Solve Router
│   ├── l164/            - Everett (Many-Worlds)
│   └── l166/            - MERA (Tensor Network)
└── theory/
    ├── metas/           - Meta-level theories (prompt geometry, etc.)
    └── ontology/        - Category structure of reasoning
```

Each lambda (L023, L097, etc.) is a self-contained mathematical module implementing a specific computational technique. They communicate through the `EpistemicTrace` format.

**Sprint 324 Addition:** `sbe_embedding.rs` provides foundation for SBE (Symmetry Breaking Engine) embedding capabilities. Scaffolded with 3 passing tests at compile time.

---

# Part IV: The SBE - Symmetry Breaking Engine

## 4.1 What is the SBE?

The SBE (Lambda L097) converts text into a quantum-mechanical density matrix representation. This is not metaphorical — it literally constructs a Hermitian positive semi-definite matrix and computes its spectral decomposition.

## 4.2 Density Matrix Construction

Given a prompt string, the SBE:

1. **Tokenizes** the prompt into semantic units
2. **Embeds** each token into a d-dimensional vector space (d is configurable, typically 8-16)
3. **Constructs the density matrix** ρ as:

```
ρ = (1/N) Σᵢ |ψᵢ⟩⟨ψᵢ|
```

where `|ψᵢ⟩` are the token embedding vectors and N is the number of tokens.

In code (`ascent/lambdas/l097/sbe/density_matrix.rs`):

```rust
pub struct DensityMatrix {
    pub data: Vec<Complex64>,  // d×d complex matrix (row-major)
    pub dim: usize,
}
```

The matrix is stored as a flat array of `Complex64` (from `num-complex`), indexed as `data[i * dim + j]` for row i, column j.

## 4.3 Eigendecomposition

The SBE performs eigendecomposition of ρ:

```
ρ = Σᵢ λᵢ |eᵢ⟩⟨eᵢ|
```

where `λᵢ` are the eigenvalues and `|eᵢ⟩` are the eigenvectors.

**What the eigenvalues mean:**

| Property | Formula | Interpretation |
|----------|---------|----------------|
| Eigenvalue λᵢ | ρ\|eᵢ⟩ = λᵢ\|eᵢ⟩ | Weight of the i-th principal semantic direction |
| All λᵢ ≥ 0 | (guaranteed by construction) | No negative probabilities |
| Σλᵢ = 1 | Tr(ρ) = 1 | Total probability is normalized |
| Largest λ₁ | max eigenvalue | Dominant semantic theme |
| Smallest λ_d | min eigenvalue | Weakest semantic component |

**Example:** For the prompt "Prove that every continuous function on [0,1] is bounded":
- λ₁ ≈ 0.45 (dominant: "mathematical proof")
- λ₂ ≈ 0.25 (secondary: "continuity/topology")
- λ₃ ≈ 0.15 (tertiary: "real analysis/compactness")
- λ₄ ≈ 0.08 (supporting: "boundedness")
- λ₅...λ_d ≈ 0.01 each (noise)

## 4.4 Derived Quantities

### Purity: Tr(ρ²)

```
Purity = Tr(ρ²) = Σᵢ λᵢ²
```

- Range: [1/d, 1] where d is the dimension
- Purity = 1: The prompt has a single clear meaning (pure state)
- Purity = 1/d: The prompt is maximally ambiguous (maximally mixed state)
- In the SolvePipeline, purity ≥ 0.85 is required to pass the Consecration Gate

**Physical analogy:** A pure state is like a laser beam (coherent, single frequency). A mixed state is like white light (incoherent, all frequencies).

### Von Neumann Entropy: S(ρ)

```
S(ρ) = -Σᵢ λᵢ ln(λᵢ)
```

(where 0·ln(0) is defined as 0)

- Range: [0, ln(d)]
- S = 0: Zero uncertainty (pure state)
- S = ln(d): Maximum uncertainty (maximally mixed)
- GOO gate threshold: S > 5.0 bits flags the prompt as potentially adversarial

**What it measures:** The amount of "surprise" or "information" contained in the prompt's semantic structure. A focused, clear prompt has low entropy. A rambling, contradictory prompt has high entropy.

### L1 Coherence: C_l1(ρ)

```
C_l1(ρ) = Σᵢ≠ⱼ |ρᵢⱼ|
```

This is the sum of absolute values of all off-diagonal elements.

- Range: [0, d(d-1)]
- C_l1 = 0: No quantum coherence (classical mixture)
- High C_l1: Strong inter-component correlations

**What it measures:** How much the different semantic components of the prompt "talk to each other." A prompt where the concepts are related has high coherence. A prompt that's a random jumble of unrelated words has low coherence.

## 4.5 Spectral Graph Analysis

Beyond the density matrix, the SBE also includes a **spectral graph** module (`sbe/spectral.rs`):

```rust
pub struct GraphLaplacian {
    pub adjacency: Vec<Vec<f64>>,
    pub degree: Vec<f64>,
    pub laplacian: Vec<Vec<f64>>,
}
```

The graph Laplacian L = D - A (degree matrix minus adjacency matrix) enables:

- **Heat kernel**: e^(-tL) — diffusion of information across the semantic graph
- **Quantum walk**: e^(-itL) — coherent propagation of semantic content
- **Spectral gap**: λ₂ (smallest nonzero eigenvalue of L) — connectivity of the prompt's semantic structure

---

# Part V: QUIP - Quantum Universal Intermediate Protocol

## 5.1 What is QUIP?

QUIP (also part of Lambda L097) is the intermediate representation that tracks how a prompt's quantum state evolves through the pipeline. If the SBE is the "snapshot" of the prompt at one moment, QUIP is the "movie" of how it changes.

## 5.2 CognitiveState and QuipState

```rust
pub struct QuipState {
    pub cognitive: CognitiveState,
    pub entropy_history: Vec<f64>,
    pub purity_history: Vec<f64>,
    pub phase: QuipPhase,
}

pub enum QuipPhase {
    Unobserved,       // Initial state — not yet measured
    Exploring,        // Entropy is increasing — branching out
    Crystallizing,    // Entropy is decreasing — converging
    Disrupted,        // Entropy spike — something went wrong
    SignOscillating,  // Alternating sign — bistable system
}
```

The phase detection uses the entropy history:

```
If entropy[-1] > entropy[-2] > entropy[-3]:  → Exploring
If entropy[-1] < entropy[-2] < entropy[-3]:  → Crystallizing
If |entropy[-1] - entropy[-2]| > 2.0:        → Disrupted
If sign(Δentropy) alternates 3+ times:       → SignOscillating
Otherwise:                                    → Unobserved
```

## 5.3 Unitary Evolution

QUIP evolves the state using unitary transformations:

### Givens Rotations

A Givens rotation G(i, j, θ) rotates the state in the (i,j) plane by angle θ:

```
G(i,j,θ) = I + (cos θ - 1)(|i⟩⟨i| + |j⟩⟨j|) + sin θ(|i⟩⟨j| - |j⟩⟨i|)
```

These are used to incrementally adjust the state as new information arrives.

### Verdict-to-Unitary Mapping

Each pipeline verdict (Proven, Disproven, etc.) maps to a specific unitary transformation:

```rust
fn verdict_to_unitary(verdict: &EpistemicVerdict) -> Matrix {
    match verdict {
        Verified => rotation(0, 1, PI/4),     // 45° rotation toward "confirmed"
        Refuted => rotation(0, 1, -PI/4),     // 45° rotation toward "denied"
        Undetermined => identity(),            // No change
        ObstructionFound => pauli_z(),         // Phase flip (sign reversal)
    }
}
```

### Kraus Operators (Decoherence)

Real-world noise is modeled by Kraus operators:

```
ρ' = Σₖ Kₖ ρ Kₖ†
```

where Kₖ are the Kraus operators satisfying Σₖ Kₖ†Kₖ = I.

The QUIP module uses decoherence to model information loss during LLM calls (the LLM doesn't perfectly preserve the prompt's structure).

---

# Part VI: Everett - Many-Worlds Proof Search

## 6.1 Architecture

The Everett engine (Lambda L164, `ascent/lambdas/l164/everett.rs`) implements a many-worlds branching proof search using a DAG (Directed Acyclic Graph):

```rust
pub struct ManyWorldsDAG {
    pub arena: EverettArena,
    pub clause_db: ClauseDatabase,
    pub root: NodeId,
}

pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}

pub struct EverettNode {
    pub id: NodeId,
    pub parent: Option<NodeId>,
    pub children: Vec<NodeId>,  // Up to 22 children
    pub amplitude: Complex64,    // Born rule weight
    pub state: BranchState,
    pub clause_set: Vec<ClauseId>,
}
```

## 6.2 Branching Strategy

Each node can branch into up to 22 children, representing different proof strategies:

1. Direct proof
2. Proof by contradiction
3. Proof by induction (multiple induction schemes)
4. Case analysis (multiple split points)
5. Constructive proof
6. Existential witness
7. Specialization (generic → specific)
8. Generalization (specific → generic)
9. ... up to 22 strategies

The number 22 comes from the enumeration of fundamental proof tactics in the system's ontology.

## 6.3 Born Rule Amplitudes

Each branch carries a complex amplitude α:

```
P(branch) = |α|² / Σ|αᵢ|²
```

The amplitude is updated by:
- **Success evidence**: α → α · (1 + δ) where δ is proportional to the evidence strength
- **Failure evidence**: α → α · (1 - δ)
- **Interference**: When two branches reach the same conclusion, their amplitudes add: α_total = α₁ + α₂

This means two partial proofs that agree constructively interfere (higher probability), while contradictory partial proofs destructively interfere (lower probability).

## 6.4 CDCL (Conflict-Driven Clause Learning)

Borrowed from SAT solver technology, CDCL prunes impossible branches:

```rust
pub struct ClauseDatabase {
    pub clauses: Vec<Clause>,
    pub watch_lists: HashMap<Literal, Vec<ClauseId>>,
}
```

When a branch reaches a contradiction:
1. The contradiction is analyzed to find the "conflict clause"
2. The clause is added to the database
3. All other branches containing the same conflict pattern are immediately pruned
4. The search backtracks to the most recent decision point that could avoid the conflict

This is the "learning" in clause learning — the system never makes the same mistake twice.

## 6.5 H^1 Cohomology Obstruction

The deepest mathematical concept in Everett. A cohomology obstruction exists when:

```
The proof goal requires global consistency, but local patches of the proof
cannot be glued together to form a global proof.
```

Formally, this is detected by computing the first cohomology group H^1 of the proof DAG:

- H^1 = 0: No obstruction. Local proofs can be glued into a global proof.
- H^1 ≠ 0: Obstruction exists. The proof strategy must be fundamentally changed.

When an obstruction is detected, Everett reports `ObstructionDetected` rather than `Inconclusive` — this is a much stronger statement. It means "this approach provably cannot work" rather than "we haven't found a proof yet."

## 6.6 Gauge Healing

When branches develop inconsistencies that aren't full obstructions, gauge healing attempts to repair them:

1. Identify the "gauge field" (the set of local-to-global transition functions)
2. Find the "gauge transformation" that minimizes the total inconsistency
3. Apply the transformation to all affected branches

This is analogous to gauge fixing in physics — choosing a consistent reference frame across all patches.

---

# Part VII: The Compiler Pipeline

## 7.1 The AutoP Language

AutoP (`.atp`) is the system's formal specification language. It declares mathematical structures:

```atp
// Example AutoP specification
manifold M {
    dimension: 3
    boundary: S2
    contractible: true
}

morphism f: M -> N {
    type: embedding
    preserves: [orientation, metric]
}

sheaf F on M {
    fiber: VectorSpace(R, 3)
    sections: smooth
}

adjunction L -| R: Cat(M) <-> Cat(N) {
    unit: eta
    counit: epsilon
}
```

## 7.2 Six-Phase Compilation

The compiler (`src/compiler/`) processes AutoP through 6 phases:

### Phase 1: Lexing (logos-based)

The lexer (`lexer.rs`) uses the `logos` crate for zero-copy tokenization:

```
Input:  "manifold M { dimension: 3 }"
Output: [KW_MANIFOLD, IDENT("M"), LBRACE, KW_DIMENSION, COLON, INT(3), RBRACE]
```

### Phase 2: Parsing (recursive descent)

The parser (`parser.rs`) builds an `AtpModule` AST:

```rust
pub struct AtpModule {
    pub manifolds: Vec<ManifoldDecl>,
    pub morphisms: Vec<MorphismDecl>,
    pub sheaves: Vec<SheafDecl>,
    pub adjunctions: Vec<AdjunctionDecl>,
    pub constraints: Vec<ConstraintDecl>,
}
```

### Phase 3: Boundary Check (H^1/H^2)

The boundary checker (`boundary_check.rs`) uses union-find over GF(2) (the field with 2 elements) to verify:

- All manifold boundaries are consistent (∂∂ = 0)
- Morphism domains/codomains match
- Sheaf restrictions are compatible
- Adjunction units/counits satisfy triangle identities

The check computes H^1 and H^2 of the specification complex. If either is nonzero, the specification has a topological obstruction and cannot be compiled.

### Phase 4: Lifetime Check (Kahn's topological sort)

The lifetime checker (`lifetime_check.rs`) ensures no circular dependencies:

```
Uses Kahn's algorithm: repeatedly remove nodes with no incoming edges.
If all nodes are removed → DAG (no cycles) → valid
If stuck with remaining nodes → cycle detected → error
```

### Phase 5: PTIR (Proof-Carrying Intermediate Representation)

The IR (`ptir.rs`) adds Z₂ grading (even/odd degree) and string diagram structure:

```rust
pub struct PtirModule {
    pub nodes: Vec<PtirNode>,
    pub edges: Vec<PtirEdge>,
    pub grading: HashMap<NodeId, Z2>,  // Even or Odd
}
```

The Z₂ grading enables the BRST (Becchi-Rouet-Stora-Tyutin) complex structure, which is used for gauge-invariant compilation.

### Phase 6: Code Generation

Three backends:
1. **Rust codegen**: Emits Rust code implementing the specification
2. **TQC (Topological Quantum Compilation)**: Compiles to topological quantum circuits
3. **Lambda emission**: Emits Tower lambda skeletons for the Ascent Tower

## 7.3 TQC Details

The TQC compiler (`compiler/tqc.rs`) is particularly interesting:

**Ising Anyons**: The computation model uses non-Abelian anyons (Ising type):
- σ (sigma): Non-Abelian anyon
- ψ (psi): Fermion
- 1: Vacuum

**Braid Words**: Computations are expressed as sequences of anyon braids:
```
σ₁σ₂σ₁ = σ₂σ₁σ₂  (Yang-Baxter equation)
```

**Magic State Distillation (15-to-1)**: To perform non-Clifford gates (T gates), 15 noisy magic states are distilled into 1 clean state. The T-count optimization minimizes the number of T gates needed.

**L1 Error Budget**: Each braid operation has an associated error. The total L1 error must stay below a threshold (typically 10^-3) for the computation to be reliable.

---

# Part VIII: The Proof Solver

## 8.1 Location and Purpose

`ascent/engine/reasoning/proof_solver.rs` (1163 lines) implements the MCTS-style proof search engine. It is the Rust-native proof finder, complementing the Python-side SolvePipeline.

## 8.2 Core Types

```rust
pub struct ProofObligation {
    pub id: String,
    pub domain: ProofDomain,
    pub goals: Vec<ProofGoal>,
    pub context: ProofContext,
    pub max_iterations: usize,
    pub tier: ThermoTier,
}

pub enum ProofDomain {
    Algebra,
    Topology,
    Analysis,
    NumberTheory,
    CategoryTheory,
    Physics,
    Combinatorics,
}

pub struct ProofResult {
    pub verdict: ProofVerdict,
    pub trace: Vec<ProofStep>,
    pub l1_residual: f64,
    pub motifs_discovered: Vec<Motif>,
}

pub enum ProofVerdict {
    Proven,
    Disproven,
    Inconclusive,
    ProofWithHoles(Vec<String>),    // Partial proof with named gaps
    ObstructionDetected(String),     // Topological impossibility
}
```

## 8.3 The 9-Phase Solve Pipeline

### Phase 1: Thermodynamic Gate

```rust
fn thermodynamic_gate(&self, obligation: &ProofObligation) -> ThermoDecision {
    match obligation.tier {
        ThermoTier::Coal => ThermoDecision::GreedySearch,
        ThermoTier::Iron => ThermoDecision::BeamSearch(4),
        ThermoTier::Silver => ThermoDecision::MCTS(100),
        ThermoTier::Gold => ThermoDecision::FullExhaustive,
        ThermoTier::Diamond => ThermoDecision::FormalVerification,
    }
```

The tier determines the computational budget:
- **Coal**: Cheapest. Greedy search, ~10 iterations.
- **Iron**: Beam search with width 4, ~50 iterations.
- **Silver**: Full MCTS with 100 rollouts.
- **Gold**: Exhaustive search within domain bounds.
- **Diamond**: Formal verification via Lean 4 bridge.

### Phase 2: L1 Computation

```rust
fn compute_l1(&self, goals: &[ProofGoal]) -> f64 {
    goals.iter().map(|g| match g.kind {
        GoalKind::ComputeSign => 1.0,
        GoalKind::VerifyParity => 0.8,
        GoalKind::FindDecomposition => 1.2,
        GoalKind::CheckCancellation => 1.0,
        GoalKind::EstablishBound => 1.5,
    }).sum()
}
```

The L1 norm measures "how much work remains." Each goal type has a different weight reflecting its difficulty. The proof search reduces L1 toward zero.

### Phase 3: Move Filtering

Generates candidate proof moves and filters impossible ones using the clause database (similar to Everett's CDCL).

### Phase 4: Scoring

Each candidate move is scored by:
```
score(move) = relevance × feasibility × novelty
```

Where:
- **relevance**: How much L1 would this move reduce?
- **feasibility**: How likely is this move to succeed?
- **novelty**: Bonus for moves not tried before (exploration vs exploitation)

### Phase 5: Iteration Scaling

Adjusts the number of iterations based on the current L1:
```
iterations = base_iterations × (l1_current / l1_initial)
```

As L1 decreases, fewer iterations are needed.

### Phase 6: Search

The actual search, determined by Phase 1's thermodynamic gate decision. For the Coal tier (greedy):

```rust
fn greedy_search(&self, state: &mut ProofState) -> ProofResult {
    (0..self.max_iterations).try_fold(state, |s, _| {
        let moves = self.generate_moves(s);
        let best = moves.iter().max_by_key(|m| m.score)?;
        self.apply_move(s, best);
        s.l1 -= 0.1;  // L1 reduces by 0.1 per step
        if s.l1 <= 0.0 { Err(ProofComplete) } else { Ok(s) }
    })
}
```

### Phase 7: Verdict Determination

```rust
fn determine_verdict(&self, state: &ProofState) -> ProofVerdict {
    if state.l1 <= 0.0 {
        ProofVerdict::Proven
    } else if state.contradiction_found {
        ProofVerdict::Disproven
    } else if state.obstruction.is_some() {
        ProofVerdict::ObstructionDetected(state.obstruction.unwrap())
    } else if state.holes.is_empty() {
        ProofVerdict::Inconclusive
    } else {
        ProofVerdict::ProofWithHoles(state.holes.clone())
    }
}
```

### Phase 8: Motif Mining

After the search completes, the solver extracts **motifs** — recurring patterns that were useful:

```rust
pub struct Motif {
    pub pattern: String,
    pub frequency: usize,
    pub success_rate: f64,
    pub domain: ProofDomain,
}
```

These motifs are stored in the ProofLedger for future use.

### Phase 9: Ledger Update

```rust
pub struct ProofLedger {
    pub motifs: Vec<Motif>,
    pub obligations_attempted: usize,
    pub obligations_proven: usize,
    pub l1_history: Vec<f64>,
}
```

The ledger is the solver's long-term memory. It accumulates motifs, tracks success rates, and provides L1 history for trend analysis.

## 8.4 Bridge to EpistemicTrace

```rust
pub fn to_epistemic_trace(&self, result: &ProofResult) -> EpistemicTrace {
    EpistemicTrace {
        morphisms: result.trace.iter().map(|step| {
            MorphismOutcome {
                source: step.from.clone(),
                target: step.to.clone(),
                success: step.reduced_l1,
                l1_delta: step.l1_before - step.l1_after,
            }
        }).collect(),
        verdict: match result.verdict {
            ProofVerdict::Proven => EpistemicVerdict::Verified,
            ProofVerdict::Disproven => EpistemicVerdict::Refuted,
            _ => EpistemicVerdict::Undetermined,
        },
        l1_residual: result.l1_residual,
        generation: self.ledger.obligations_attempted as u64,
    }
}
```

This is how the proof solver's output flows back into the courage pipeline — it's converted to the universal `EpistemicTrace` format.

## 8.5 Curator Verdict Mapping

```rust
pub fn to_curator_verdict(&self, result: &ProofResult) -> CuratorVerdict {
    match result.verdict {
        ProofVerdict::Proven => CuratorVerdict::Accept,
        ProofVerdict::Disproven => CuratorVerdict::Composted,
        ProofVerdict::Inconclusive => CuratorVerdict::Deferred,
        ProofVerdict::ProofWithHoles(_) => CuratorVerdict::Deferred,
        ProofVerdict::ObstructionDetected(_) => CuratorVerdict::TopologicallyIrreducible,
    }
}
```

---

# Part IX: Sample Prompt Walkthrough

## 9.1 The English Prompt

```
"Prove that the sum of the first n odd numbers equals n squared."
```

## 9.2 The AutoP Equivalent

```atp
// prove_odd_sum.atp
// Sum of first n odd numbers = n²

manifold NaturalNumbers {
    dimension: 1
    boundary: empty
    contractible: true
    base_type: Nat
}

morphism odd_sequence: NaturalNumbers -> NaturalNumbers {
    type: embedding
    definition: "n -> 2*n - 1"
    preserves: [ordering]
}

morphism partial_sum: NaturalNumbers -> NaturalNumbers {
    type: surjection
    definition: "n -> sum(odd_sequence(k), k=1..n)"
    preserves: [ordering]
}

morphism square: NaturalNumbers -> NaturalNumbers {
    type: embedding
    definition: "n -> n * n"
    preserves: [ordering]
}

adjunction induction -| base_case: Cat(NaturalNumbers) <-> Cat(NaturalNumbers) {
    unit: "n -> verify(partial_sum(n) = square(n))"
    counit: "verify(partial_sum(1) = square(1))"
}

constraint proof_goal {
    statement: "forall n: Nat, partial_sum(n) = square(n)"
    method: induction
    base: "partial_sum(1) = 1 = 1^2 = square(1)"
    step: "partial_sum(n+1) = partial_sum(n) + odd_sequence(n+1)
           = n^2 + (2(n+1) - 1)
           = n^2 + 2n + 1
           = (n+1)^2
           = square(n+1)"
}
```

## 9.3 Inside the SBE

When `sbe_density_matrix("Prove that the sum of the first n odd numbers equals n squared")` is called:

**Step 1: Token embedding** (dimension d = 8 for this example)

The prompt is decomposed into semantic tokens and each is embedded:
```
"prove"      → |ψ₁⟩ = [0.9, 0.1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]  (proof-dominant)
"sum"        → |ψ₂⟩ = [0.0, 0.0, 0.8, 0.3, 0.0, 0.0, 0.0, 0.0]  (arithmetic)
"first_n"    → |ψ₃⟩ = [0.0, 0.0, 0.3, 0.0, 0.7, 0.0, 0.0, 0.0]  (quantification)
"odd"        → |ψ₄⟩ = [0.0, 0.0, 0.2, 0.6, 0.0, 0.3, 0.0, 0.0]  (number theory)
"numbers"    → |ψ₅⟩ = [0.0, 0.0, 0.4, 0.5, 0.2, 0.0, 0.0, 0.0]  (arithmetic)
"equals"     → |ψ₆⟩ = [0.0, 0.5, 0.0, 0.0, 0.0, 0.0, 0.5, 0.0]  (equality)
"n_squared"  → |ψ₇⟩ = [0.0, 0.0, 0.3, 0.0, 0.6, 0.0, 0.0, 0.4]  (algebraic)
```

**Step 2: Density matrix construction**

```
ρ = (1/7) Σᵢ₌₁⁷ |ψᵢ⟩⟨ψᵢ|
```

This produces an 8×8 Hermitian matrix. The diagonal elements represent the "probability" of each semantic dimension, and the off-diagonal elements represent correlations between dimensions.

**Step 3: Eigendecomposition**

```
Eigenvalues: [0.352, 0.241, 0.178, 0.112, 0.067, 0.031, 0.014, 0.005]
```

**Step 4: Derived quantities**

```
Purity    = Σλᵢ² = 0.352² + 0.241² + ... = 0.224
Entropy   = -Σλᵢ ln(λᵢ) = 1.72 bits
L1_coh    = Σᵢ≠ⱼ|ρᵢⱼ| = 0.89
```

**Interpretation:**
- Purity 0.224 is moderate — the prompt has a clear main theme but several sub-themes
- Entropy 1.72 bits is low — the prompt is focused and unambiguous
- L1 coherence 0.89 is high — the concepts are strongly interrelated

**Step 5: Ablation classification**

```
λ₁ = 0.352 → Structural  (removing "prove" destroys the task)
λ₂ = 0.241 → Structural  (removing "sum" removes the object)
λ₃ = 0.178 → Structural  (removing "odd" removes the constraint)
λ₄ = 0.112 → Supporting   (quantification context)
λ₅ = 0.067 → Supporting   (algebraic context)
λ₆ = 0.031 → Decorative   (can be simplified away)
λ₇ = 0.014 → Decorative   (noise)
λ₈ = 0.005 → Decorative   (noise)
```

## 9.4 Inside QUIP

The QUIP state tracker monitors the SBE state as the pipeline processes:

```
Time 0 (initial):
  Phase: Unobserved
  Entropy: 1.72
  Purity: 0.224

Time 1 (after perception):
  Phase: Exploring
  Entropy: 1.85 (increased — system is considering multiple approaches)
  Purity: 0.198

Time 2 (after retinue):
  Phase: Crystallizing
  Entropy: 1.41 (decreased — converging on induction)
  Purity: 0.312

Time 3 (after Everett):
  Phase: Crystallizing
  Entropy: 0.89 (further decrease — proof path confirmed)
  Purity: 0.456

Time 4 (after healing):
  Phase: Crystallizing
  Entropy: 0.34 (near-pure state)
  Purity: 0.871

Time 5 (after consecration):
  Phase: Crystallizing → PASS (purity ≥ 0.85 ✓, H¹ = 0 ✓)
  Entropy: 0.28
  Purity: 0.892
```

**Unitary applied at each step:**

```
After retinue (induction identified):
  U₁ = G(0, 4, π/6)  — Givens rotation linking "proof" to "quantification" (induction)

After Everett (branch confirmed):
  U₂ = G(2, 3, π/4)  — Rotate "arithmetic" toward "number theory" (odd number properties)

After healing (no issues found):
  U₃ = I              — Identity (no correction needed)
```

## 9.5 Inside Everett

The Many-Worlds DAG for this prompt:

```
Root: "Prove Σ(2k-1, k=1..n) = n²"
├── Branch 1: Direct algebraic proof (amplitude: 0.3+0.0i)
│   └── Apply telescoping sum identity
│       └── DEADEND: doesn't naturally telescope
├── Branch 2: Proof by induction (amplitude: 0.7+0.0i)   ← WINNER
│   ├── Base case: n=1 → 1 = 1² ✓ (amplitude: 0.7+0.0i)
│   └── Inductive step: assume for n, prove for n+1
│       └── Σ(k=1..n+1)(2k-1) = n² + (2(n+1)-1) = n² + 2n + 1 = (n+1)² ✓
├── Branch 3: Geometric proof (amplitude: 0.2+0.1i)
│   └── Arrange odd numbers as L-shaped gnomons around squares
│       └── Visual proof (valid but not formal)
├── Branch 4: Combinatorial proof (amplitude: 0.1+0.0i)
│   └── Count lattice points
│       └── PRUNED by CDCL (subsumes Branch 2's approach)
```

**Born rule probabilities:**
```
P(Branch 1) = |0.3|² / (0.09 + 0.49 + 0.05 + 0.01) = 0.09/0.64 = 14.1%
P(Branch 2) = |0.7|² / 0.64 = 0.49/0.64 = 76.6%     ← Selected
P(Branch 3) = |0.2+0.1i|² / 0.64 = 0.05/0.64 = 7.8%
P(Branch 4) = |0.1|² / 0.64 = 0.01/0.64 = 1.6%
```

**CDCL learned clauses:**
```
Clause 1: ¬(telescoping ∧ odd_sum)  — "telescoping doesn't work for odd sums"
Clause 2: ¬(combinatorial ∧ ¬induction)  — "combinatorial approach requires induction anyway"
```

**H¹ check:** H¹ = 0 (no obstruction — induction is valid for this problem)

## 9.6 Inside the Proof Solver

```
ProofObligation:
  domain: NumberTheory
  goals: [
    { kind: EstablishBound, description: "base case n=1", weight: 1.5 },
    { kind: VerifyParity, description: "parity preservation", weight: 0.8 },
    { kind: ComputeSign, description: "inductive step sign", weight: 1.0 },
  ]
  tier: Iron (beam search with width 4)

Initial L1 = 1.5 + 0.8 + 1.0 = 3.3

Step 1: Verify base case (L1: 3.3 → 1.8)
  Move: substitute n=1, compute 2(1)-1=1=1²
  Result: ✓ Goal "base case" resolved

Step 2: Check parity (L1: 1.8 → 1.0)
  Move: odd + odd = even, even + odd = odd, n² parity matches Σ parity
  Result: ✓ Goal "parity preservation" resolved

Step 3: Compute inductive step (L1: 1.0 → 0.0)
  Move: n² + (2n+1) = (n+1)², expand and verify
  Result: ✓ Goal "inductive step sign" resolved

Verdict: Proven (L1 = 0.0)
Motifs discovered: ["induction_on_nat", "square_completion", "odd_sum_gnomon"]
```

## 9.7 Sign Field Analysis

The `courage_build_sign_field()` function creates a 28-dimensional feature vector for the solution:

```
Dimensions (subset):
  dim[0]  = 0.92  (mathematical_rigor)
  dim[1]  = 0.85  (logical_completeness)
  dim[2]  = 0.78  (notational_consistency)
  dim[3]  = 0.95  (base_case_coverage)
  dim[4]  = 0.91  (inductive_step_validity)
  dim[5]  = 0.60  (generalizability)
  dim[6]  = 0.45  (computational_efficiency)
  dim[7]  = 0.30  (elegance)
  ...
  dim[27] = 0.88  (domain_appropriateness)
```

The CONCEPT_ANGLES[28] array maps these to semantic concepts:
```
CONCEPT_ANGLES = [
    "rigor", "completeness", "notation", "base_cases", "induction",
    "generality", "efficiency", "elegance", "clarity", "depth",
    "breadth", "novelty", "correctness", "consistency", "modularity",
    "simplicity", "robustness", "scalability", "formality", "intuition",
    "constructivity", "computability", "decidability", "categoricity",
    "functoriality", "naturality", "universality", "appropriateness"
]
```

## 9.8 Torsion Ratio

For this proof:
```
purity = 0.892
tail_eigenvalues = [0.031, 0.014, 0.005] → sum = 0.050
torsion_ratio = 0.892 / 0.050 = 17.84

Since 17.84 > 10.0 → Classification: "honest"
```

This means the solution has high structural integrity and low noise — a confident result.

## 9.9 Consecration Gate

```
Gate 1 (Episteme): purity = 0.892 ≥ 0.85 ✓, H¹ = 0 ✓  → PASS
Gate 2 (Aletheia): no "sorry", "todo", "placeholder"    → PASS
Gate 3 (Curious):  fn_count = 3 (base, step, combine) ≥ 2 → PASS

CONSECRATED ✓
```

## 9.10 Final Verdict

```
{
  "verdict": "Proven",
  "confidence": 0.966,
  "method": "mathematical_induction",
  "l1_residual": 0.0,
  "torsion_ratio": 17.84,
  "torsion_class": "honest",
  "eigenvalue_spectrum": [0.352, 0.241, 0.178, 0.112, 0.067, 0.031, 0.014, 0.005],
  "structural_eigenvalues": 3,
  "decorative_eigenvalues": 3,
  "quip_final_phase": "Crystallizing",
  "everett_winning_branch": "induction",
  "everett_branch_probability": 0.766,
  "cdcl_learned_clauses": 2,
  "h1_obstruction": false,
  "motifs": ["induction_on_nat", "square_completion", "odd_sum_gnomon"]
}
```

---

# Part X: Mathematical Foundations

## 10.1 L1 Norms and Why They Matter

The L1 norm appears everywhere in Anomalon. Here's why:

**Definition:** For a vector x = (x₁, ..., xₙ), the L1 norm is:
```
||x||₁ = Σᵢ |xᵢ|
```

**Why L1 and not L2 (Euclidean)?**

L1 is **sparsity-promoting**. When you minimize the L1 norm, you drive components to exactly zero. This means:
- In proof search: L1 drives unresolved goals to exactly zero (fully resolved)
- In SBE: L1 coherence measures only the nonzero off-diagonal elements
- In Everett: L1 on the obstruction complex drives obstructions to zero

L2 would spread residuals evenly across all components — you'd get "a little bit wrong everywhere" instead of "exactly right on most things."

**The L1 Coboundary Norm:**

For a simplicial complex K with a function f: K → R, the coboundary operator δ maps:
```
δf(σ) = Σ (oriented faces of σ) f(face)
```

The L1 coboundary norm is:
```
||δf||₁ = Σ_σ |δf(σ)|
```

This measures "how much f fails to be a cocycle" — i.e., how inconsistent the local data is. When ||δf||₁ = 0, f is globally consistent.

## 10.2 Density Matrices and Quantum Information

**Why density matrices?**

A density matrix ρ is the most general description of a quantum state. Unlike a state vector |ψ⟩ (which describes a definite state), ρ can describe:
- **Pure states**: ρ = |ψ⟩⟨ψ| (exactly one state, no uncertainty)
- **Mixed states**: ρ = Σᵢ pᵢ|ψᵢ⟩⟨ψᵢ| (classical mixture of states)

For Anomalon, the prompt is inherently a mixed state — it could mean several things, and the SBE quantifies this ambiguity.

**Properties:**
1. ρ† = ρ (Hermitian — all eigenvalues are real)
2. Tr(ρ) = 1 (normalized — total probability is 1)
3. ρ ≥ 0 (positive semi-definite — no negative probabilities)

**Von Neumann entropy** S(ρ) = -Tr(ρ ln ρ) = -Σᵢ λᵢ ln λᵢ is the quantum generalization of Shannon entropy. It measures the information content of the state.

## 10.3 Lefschetz Thimbles

**The sign problem:** In path integral calculations, contributions can oscillate wildly (positive and negative), causing catastrophic cancellation when summed. This makes direct computation infeasible.

**Lefschetz thimbles** solve this by deforming the integration contour in complex space:

1. Find critical points z* of the action S(z): ∂S/∂z = 0
2. For each critical point, define the **thimble** J_σ as the set of points that flow INTO z* under the gradient anti-holomorphic flow:
   ```
   dz/dt = -∂S̄/∂z̄
   ```
3. On each thimble, the imaginary part of S is constant: Im(S) = Im(S(z*))
4. The integral along a thimble has no sign problem — all contributions are positive

**In Anomalon:** The Lefschetz thimble engine (L023_1) deforms the "solution space" to find stable computation paths. Critical points correspond to possible solutions, and the thimble flow identifies which solutions are stable (attractive) vs unstable (repulsive).

## 10.4 Cohomology and Obstructions

**What is H^1?**

For a simplicial complex K:
- H⁰(K): Connected components (global sections)
- H¹(K): "Loops that aren't boundaries" (obstructions to global consistency)
- H²(K): "Shells that aren't filled" (higher obstructions)

**In Anomalon:**
- H¹ = 0 means: local proof patches can be glued into a global proof
- H¹ ≠ 0 means: there's a topological obstruction preventing any global proof via this approach

**Concrete example:** Consider trying to prove "there exists a continuous function f: S¹ → R that is injective" (an embedding of the circle into the reals). H¹(S¹) = Z ≠ 0. The loop in S¹ prevents any injective continuous map to R. Anomalon's H¹ check would detect this impossibility immediately, rather than searching fruitlessly.

## 10.5 Born Rule and Amplitudes

The Born rule from quantum mechanics:
```
P(outcome) = |amplitude|²
```

In Everett's branching:
- Each branch has a complex amplitude α ∈ C
- The probability of selecting branch i is P(i) = |αᵢ|² / Σⱼ|αⱼ|²
- **Constructive interference**: Two branches reaching the same conclusion add amplitudes (α₁ + α₂), so P = |α₁ + α₂|² ≥ 0
- **Destructive interference**: Contradictory branches can cancel: if α₁ = -α₂, then P = 0

This elegantly handles situations where multiple lines of evidence either reinforce or contradict each other.

## 10.6 CDCL (Conflict-Driven Clause Learning)

From SAT solver research (Davis-Putnam-Logemann-Loveland with clause learning):

1. **Decision**: Choose an unassigned variable, assign it True or False
2. **Unit propagation**: Deduce forced assignments
3. **Conflict**: If a contradiction is found, analyze the conflict graph
4. **Learn**: Extract a conflict clause (a combination of assignments that provably leads to contradiction)
5. **Backjump**: Non-chronological backtracking to the earliest point that avoids the conflict

**In Anomalon:** Variables = proof strategy decisions. Clauses = constraints between strategies. Conflict = two strategies that can't both be true. Learning = "if you try X and Y together, you'll fail."

## 10.7 Gauge Theory and Healing

**Gauge symmetry** means that multiple mathematical descriptions correspond to the same physical reality. A gauge transformation changes the description without changing the physics.

**In Anomalon:** When different parts of a proof use different conventions or reference frames, gauge healing finds a consistent convention that makes all parts agree.

Example: One branch proves "f is bounded above by M" and another proves "g < N where g = -f." These use opposite sign conventions. Gauge healing recognizes that flipping the sign in one branch makes them consistent.

## 10.8 The Maurer-Cartan Equation

From differential geometry and DGLA (Differential Graded Lie Algebra):

```
dα + ½[α, α] = 0
```

Where α is a connection form, d is the exterior derivative, and [·,·] is the Lie bracket.

**In the PRM:** A solution satisfying the Maurer-Cartan equation has consistent internal structure — its "curvature" vanishes. If it fails the MC equation, the solution has an internal inconsistency that manifests as nonzero curvature.

**PrunedMaurerCartan** means: the solution's internal structure is self-contradictory.

## 10.9 Sheaf Cohomology

A **sheaf** assigns data to open sets in a topological space, with consistency conditions on overlaps.

**Sheaf obstruction:** Data defined on individual patches that cannot be consistently glued. This is measured by sheaf cohomology H¹(X, F) where X is the space and F is the sheaf.

**PrunedSheafObstruction** means: the solution provides partial answers that are individually valid but cannot be combined into a single coherent answer.

---

# Appendix A: The PyO3 Bridge — Complete Reference

## Registration (lib.rs)

All Python-accessible types and functions are registered in `lib.rs`:

```rust
#[pymodule]
fn anomalon_core(_py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    // Version
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;

    // OmegaEngine Python bridge (app, ast, compiler, family)
    crate::omega_engine::oe_adapters::python_bridge::register(m)?;

    // Prompt Geometry
    m.add_class::<PromptClass>()?;
    m.add_class::<MorphismType>()?;
    m.add_class::<PromptGeometry>()?;
    m.add_function(wrap_pyfunction!(perceive, m)?)?;
    m.add_function(wrap_pyfunction!(rs_out_prompt, m)?)?;
    m.add_function(wrap_pyfunction!(rs_out_prompt_verbose, m)?)?;

    // SBE
    m.add_function(wrap_pyfunction!(sbe_density_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_config_default, m)?)?;

    // Solve Router
    m.add_class::<SolvePath>()?;
    m.add_function(wrap_pyfunction!(choose_solve_path, m)?)?;

    // MERA
    crate::ascent::lambdas::l166::mera::register(m)?;

    // Lefschetz Thimble
    crate::ascent::algebra::morphisms::l023_1::lefschetz_thimble::register_pyo3(m)?;

    // Everett
    crate::ascent::lambdas::l164::everett::register_pyo3(m)?;

    // Courage Bridge (15 functions)
    crate::omega_engine::oe_adapters::python_bridge::courage_bridge::register_pyo3(m)?;

    // Tower Projection
    crate::ascent::engine::reasoning::tower_projection::register_pyo3(m)?;

    // TOC Engine
    crate::omega_engine::oe_infrastructure::toc_engine::register(m)?;

    // Compost Conversion
    crate::omega_engine::oe_infrastructure::compost_conversion::register_pyo3(m)?;

    // Narrative Service
    crate::ascent::engine::runtime::narrative_service::register_pyo3(m)?;

    Ok(())
}
```

## Data Flow Diagram

```
User Input (English)
    │
    ▼
omega_cli.py → courage/cli.py → "solve" command
    │
    ▼
courage/application/solve.py :: SolvePipeline
    │
    ├──────────────────────── PyO3 Bridge ────────────────────────┐
    │                                                              │
    ▼                                                              ▼
┌─────────────────────────────────────────────────────────────────────┐
│                     RUST: anomalon_core                             │
│                                                                     │
│  perceive() ──────────┐                                            │
│  rs_out_prompt() ─────┤ Prompt                                     │
│  rs_out_prompt_verbose()┤ Geometry                                  │
│                        │ (Meta 04)                                  │
│                        ▼                                            │
│  sbe_density_matrix() ─── SBE (L097) ─── eigenvalues, purity,     │
│                            │              entropy, L1 coherence     │
│                            ▼                                        │
│  QUIP state tracking ──── QuipState ──── phase detection,          │
│                            │              entropy/purity history    │
│                            ▼                                        │
│  courage_build_sign_field() ── 28-dim semantic vector              │
│  courage_evaluate_holography() ── AdS/CFT bulk lift                │
│  courage_evaluate_geodesic_prm() ── geometric PRM                  │
│  courage_ablation_study() ── eigenvalue classification             │
│  courage_rotation_hint() ── perpendicular approach vectors          │
│  courage_torsion_ratio() ── zero-trust scoring                     │
│  courage_consecration_gate() ── three-turn quality gate            │
│                            │                                        │
│  lefschetz_thimble_analyze() ── contour deformation (L023_1)       │
│  everett_branch_and_heal() ── many-worlds DAG (L164)               │
│  narrative_render() ── 15-act narrative (UNS)                      │
│  tower_project() ── lambda selection                               │
│                            │                                        │
│  ProofSolver ──────────── 9-phase search ── motif mining           │
│  (not directly called     └── EpistemicTrace                       │
│   from Python yet)                                                  │
│                                                                     │
│  AutoP Compiler ──── 6-phase pipeline ── .atp → PTIR → codegen    │
│  TQC ──── topological quantum compilation ── anyon braids          │
│                                                                     │
└─────────────────────────────────────────────────────────────────────┘
    │
    ▼
SolvePipeline continues:
    act_retinue (Gemini LLM) → act_prm_gate → act_margarita →
    act_everett → act_escalation → act_healing →
    act_consecration → act_verdict → act_intern →
    act_abadonna → _write_narrative
    │
    ▼
Final Output: Narrative + Verdict + Trace
```

---

# Appendix B: The 28 CONCEPT_ANGLES

The complete mapping of the 28-dimensional sign field:

| Dim | Concept | Weight Range | Meaning |
|-----|---------|-------------|---------|
| 0 | mathematical_rigor | [0, 1] | How formally correct is the solution? |
| 1 | logical_completeness | [0, 1] | Are all cases covered? |
| 2 | notational_consistency | [0, 1] | Is notation used consistently? |
| 3 | base_case_coverage | [0, 1] | Are base cases handled? |
| 4 | inductive_validity | [0, 1] | Is the inductive step valid? |
| 5 | generalizability | [0, 1] | Can the result be generalized? |
| 6 | computational_efficiency | [0, 1] | Is computation efficient? |
| 7 | elegance | [0, 1] | Is the solution aesthetically clean? |
| 8 | clarity | [0, 1] | Is the solution easy to understand? |
| 9 | depth | [0, 1] | Does it go beyond the surface? |
| 10 | breadth | [0, 1] | Does it cover related areas? |
| 11 | novelty | [0, 1] | Is the approach original? |
| 12 | correctness | [0, 1] | Is the final answer correct? |
| 13 | consistency | [0, 1] | Are internal claims consistent? |
| 14 | modularity | [0, 1] | Is the proof modular/composable? |
| 15 | simplicity | [0, 1] | Is it as simple as possible? |
| 16 | robustness | [0, 1] | Does it handle edge cases? |
| 17 | scalability | [0, 1] | Does it scale to larger inputs? |
| 18 | formality | [0, 1] | How formal is the presentation? |
| 19 | intuition | [0, 1] | Does it build intuition? |
| 20 | constructivity | [0, 1] | Is it constructive (gives a witness)? |
| 21 | computability | [0, 1] | Can the result be computed? |
| 22 | decidability | [0, 1] | Is the question decidable? |
| 23 | categoricity | [0, 1] | Is the structure categorical? |
| 24 | functoriality | [0, 1] | Does the map respect structure? |
| 25 | naturality | [0, 1] | Is the transformation natural? |
| 26 | universality | [0, 1] | Does it satisfy a universal property? |
| 27 | domain_appropriateness | [0, 1] | Is the approach appropriate for the domain? |

---

# Appendix C: Thermodynamic Tiers

| Tier | Search Strategy | Budget | Use Case |
|------|----------------|--------|----------|
| Coal | Greedy | ~10 iterations | Quick checks, simple facts |
| Iron | Beam (width 4) | ~50 iterations | Standard proofs, moderate complexity |
| Silver | MCTS (100 rollouts) | ~500 iterations | Complex proofs, multiple approaches |
| Gold | Exhaustive | ~5000 iterations | Research-level problems |
| Diamond | Formal (Lean 4) | Unbounded | Mathematical certainty required |

The tier is selected by the solve router (L161: `choose_solve_path()`) based on:
1. Prompt entropy (higher → higher tier)
2. Domain difficulty (number theory → higher than arithmetic)
3. Explicit user request ("formally verify" → Diamond)
4. Historical motif availability (if known motifs apply → lower tier)

---

# Appendix D: Glossary

| Term | Definition |
|------|-----------|
| **Amplitude** | Complex number encoding both magnitude and phase of a quantum state |
| **Anyon** | Quasiparticle with non-Abelian exchange statistics (neither boson nor fermion) |
| **AutoP** | Anomalon's formal specification language for mathematical structures |
| **BRST** | Becchi-Rouet-Stora-Tyutin complex for gauge-invariant compilation |
| **CDCL** | Conflict-Driven Clause Learning from SAT solver research |
| **Coboundary** | The dual of the boundary operator; maps n-cochains to (n+1)-cochains |
| **Consecration** | The three-turn quality gate (Episteme, Aletheia, Curious) |
| **Density matrix** | Hermitian positive semi-definite matrix with trace 1 describing a quantum state |
| **Eigenvalue** | Scalar λ such that Av = λv; measures the "weight" of a principal direction |
| **Epistemic trace** | Universal output format recording morphism outcomes and verdicts |
| **Everett** | Many-worlds branching proof search engine (Lambda L164) |
| **GOO** | Gate of Ontological Ordering; entropy threshold check |
| **Gauge healing** | Finding consistent reference frames across proof patches |
| **H^1** | First cohomology group; measures global inconsistency obstructions |
| **Kraus operator** | Quantum operation modeling noise/decoherence |
| **L1 norm** | Sum of absolute values; promotes sparsity |
| **Lambda** | A self-contained mathematical module in the Ascent Tower |
| **Lefschetz thimble** | Steepest descent contour in complex space solving the sign problem |
| **Maurer-Cartan** | Equation dα + ½[α,α] = 0 for flat connections |
| **MCTS** | Monte Carlo Tree Search |
| **MERA** | Multiscale Entanglement Renormalization Ansatz (tensor network) |
| **MGO** | Minimal Governing Object — smallest essential structure |
| **Morphism** | Structure-preserving map between objects |
| **Motif** | Recurring proof pattern extracted by motif mining |
| **PTIR** | Proof-carrying Type Intermediate Representation |
| **Purity** | Tr(ρ²); measures how "pure" (unambiguous) a state is |
| **PyO3** | Rust-Python FFI framework |
| **QUIP** | Quantum Universal Intermediate Protocol |
| **SBE** | Symmetry Breaking Engine (Lambda L097) |
| **Sheaf** | Assignment of data to open sets with gluing conditions |
| **TQC** | Topological Quantum Compilation |
| **Torsion ratio** | purity / tail_eigenvalues; trust metric |
| **Tower** | The Omniversal Ascent Tower of adjunctions |
| **UNS** | Universal Narrative Service |
| **Von Neumann entropy** | S(ρ) = -Tr(ρ ln ρ); information content of a quantum state |

---

# Part XIII: The JSONL Knowledge Store

## 13.1 Directory Layout

All persistent knowledge lives under `courage/.intelligence/.knowledge/`:

```
.intelligence/.knowledge/
├── unified_oe_trace.jsonl          ← Master trace log (every solve run)
├── crystallizations.jsonl          ← Crystallization attempts (compost → lambda)
├── energy_fitness.jsonl            ← Per-run energy/timing metrics
├── events_spine.jsonl              ← Classification events (classify, self-observe)
├── file_manifest.jsonl             ← Content-hashed file inventory
├── pontius_pilate_crystallizations.jsonl  ← PP crystallization verdicts
├── prompt_history.jsonl            ← Prompt perception snapshots
├── reasoning_graphs.jsonl          ← Serialized ReasoningGraph DAGs
├── .external_knowledge/            ← Ingested domain knowledge (200+ files)
├── .finetuning/                    ← Fine-tuning datasets
├── .hardened_lambdas/              ← Promoted lambda registry
├── .promoted_prompts/              ← Promoted prompt cache + curator journal
└── .universal_basis/               ← Universal basis embeddings
```

## 13.2 `unified_oe_trace.jsonl` — The Master Log

**Written by:** `solve.py:_append_trace()` (line ~2050) after every solve run
**Read by:** `courage_motif_mining()`, compost analysis, Intern's Report

**Schema (one JSON object per line):**

```json
{
  "timestamp": "2026-03-05T04:14:27Z",
  "run_id": "47093419-68e8-40fa-9383-9ae1f004e8af",
  "model": "gemini-3.1-pro-preview",
  "fingerprint": "dbc1c54947d2f042",
  "prompt_length": 1357,
  "perception": {
    "prompt_class": "PromptClass.Hostile",
    "morphism_type": "MorphismType.Verify",
    "entropy": 0.7213,
    "coherence": 0.8476,
    "decidability": 0.2787,
    "hostility": 0.8
  },
  "sbe": {
    "purity": 0.522513,
    "entropy_bits": 1.6604,
    "l1_coherence": 4.7327,
    "nonzero_eigenvalues": 28
  },
  "verdict": {
    "verdict": "COMPOSTED",
    "epistemic_value": 0.1,
    "quality": 0.1,
    "reason": "The proof is completely missing...",
    "failure_modes": ["incomplete_proof", "typeclass_synthesis_failure"]
  }
}
```

**Fields explained:**

| Field | Purpose |
|-------|---------|
| `timestamp` | ISO-8601 UTC when the solve run completed |
| `run_id` | UUID v4 uniquely identifying this solve run |
| `model` | LLM model used (e.g., `gemini-2.5-flash`, `gemini-3.1-pro-preview`) |
| `fingerprint` | BLAKE3 hash of the prompt (for deduplication and antibody matching) |
| `prompt_length` | Character count of the original prompt |
| `perception.prompt_class` | PromptClass from `perceive()`: Definition, Hostile, Question, etc. |
| `perception.morphism_type` | MorphismType: Compute, Verify, Generate, Transform, etc. |
| `perception.entropy` | Shannon entropy of prompt token distribution [0, 1] |
| `perception.coherence` | Internal consistency score [0, 1] |
| `perception.decidability` | How decidable the question is [0, 1] |
| `perception.hostility` | Adversarial intent detection [0, 1] |
| `sbe.purity` | Tr(rho^2) of the prompt's density matrix |
| `sbe.entropy_bits` | Von Neumann entropy in bits |
| `sbe.l1_coherence` | Sum of absolute off-diagonal elements |
| `sbe.nonzero_eigenvalues` | Number of eigenvalues > epsilon |
| `verdict.verdict` | Final outcome: CRYSTALLIZED, COMPOSTED, COAL |
| `verdict.failure_modes` | List of failure categories (feeds antibody system) |

This file is the **primary data source** for motif mining. The Intern's Report reads it to count failure patterns and synthesize antibodies.

## 13.3 `energy_fitness.jsonl` — Timing and Cost

**Written by:** `solve.py` after pipeline completion
**Read by:** Energy Auditor (Act XIV in UNS)

```json
{
  "run_id": "849de93a-...",
  "start_time": 1772841608.99,
  "stages": {
    "monkey_generation": {"duration_s": 12.045},
    "jester_critique": {"duration_s": 1.024},
    "sentinel_validation": {"duration_s": 4.294},
    "curator_verdict": {"duration_s": 5.921}
  },
  "total_tokens_est": 2236,
  "llm_calls": 4,
  "total_duration_s": 33.176,
  "verdict": "COMPOSTED"
}
```

Tracks per-stage wall-clock time, estimated token usage, and LLM call count. Used for budget enforcement and thermodynamic solvency analysis.

## 13.4 `events_spine.jsonl` — Classification Events

**Written by:** `cli.py:_cmd_classify()` and `_cmd_self_observe()`
**Read by:** Event dashboards, metrics command

```json
{
  "event_id": "3fd413c5-...",
  "occurred_at": "2026-03-06T10:40:56Z",
  "event_type": "classification_complete",
  "subject_type": "omega_engine",
  "severity": "INFO",
  "details": {
    "verdict": "Coal",
    "error_count": 5,
    "files_scanned": 500,
    "by_rule": {"Ω005": 499, "Ω004": 5993, "Ω010": 7475}
  }
}
```

Records codebase classification events with per-rule violation counts. The Ω-rules (Ω001 through Ω012) are the Omega Engine's code quality rules.

## 13.5 `crystallizations.jsonl` — Compost-to-Lambda Attempts

**Written by:** `autop_distiller.rs` / `courage crystallize` command
**Read by:** Tower integration, lambda registry

```json
{
  "timestamp": "1772872771",
  "motif_signature": "COMPOST→GENERIC→Nomonkeyoutputgenerated",
  "primary_trap": "GenericCompostFailure",
  "motif_frequency": 28,
  "lean_file": "/home/.../Lambda421Obstruction.lean",
  "lean_verdict": {"Failed": "lake build failed..."},
  "rust_file": "/home/.../l421_compost_generic.rs",
  "intern_verdict": "Approved",
  "tower_integrated": false,
  "cargo_check_passed": false,
  "lambda_id": 421
}
```

Each record is one crystallization attempt: a recurring failure pattern (motif) was detected, a Lean 4 formalization was generated, and the result was either integrated into the Tower or rejected.

## 13.6 `pontius_pilate_crystallizations.jsonl` — PP Verdicts

**Written by:** Pontius Pilate agent during tower audits
**Read by:** Tower integrity checks, sprint reports

Contains detailed crystallization verdicts from the Pontius Pilate obstruction manager, including:
- Structural deficiency analysis
- H^1 coboundary norm computations
- Lambda proposal evaluations
- Kolmogorov compression checks

## 13.7 `prompt_history.jsonl` — Perception Snapshots

**Written by:** `solve.py:_append_trace()` (early pipeline format)
**Read by:** Prompt genealogy, fingerprint matching

```json
{
  "timestamp": "2026-03-04T04:06:43Z",
  "trace_id": "7c15f8c040fb5e01",
  "perception": {
    "source": "omega_py",
    "prompt_length": 89,
    "geometry": {
      "morphism_type": "MorphismType.Verify",
      "entropy": 0.605728,
      "coherence": 0.988764,
      "decidability": 0.394272
    },
    "lambda_range": {"start": null, "end": null}
  },
  "execution": {"rounds": [], "verdict": null},
  "learning": {"fitness_vector": null, "pagerank": null},
  "lineage": {"parent_id": null, "generation": 0}
}
```

Captures the full perception + execution + learning + lineage chain for each prompt. The `lineage` field tracks prompt evolution (parent prompts that spawned this one).

## 13.8 `reasoning_graphs.jsonl` — Serialized DAGs

**Written by:** `solve.py` after reasoning graph construction
**Read by:** Visualization tools, post-mortem analysis

```json
{
  "timestamp": "2026-03-07T04:54:30Z",
  "run_id": "d5fdb7a2-...",
  "reasoning_graph": {
    "num_nodes": 1,
    "edges": [],
    "node_labels": {"0": "atomic"},
    "topology": "linear",
    "branch_points": [],
    "merge_points": [],
    "dead_ends": [],
    "graph_hash": "4f53cda18c2baa0c"
  }
}
```

Serializes the ReasoningGraph DAG (from `bridges/reasoning_graph.py`) with topology classification (linear, tree, DAG), branch/merge/dead-end detection, and a content hash.

## 13.9 `file_manifest.jsonl` — Content Inventory

**Written by:** `courage stamp` or file scanning
**Read by:** Content hash verification, governance checks

```json
{
  "path": "anomalon_kernel/.agents/abadonna.md",
  "content_hash": "ce1d433d36705057...",
  "version": 3,
  "timestamp": "2026-03-12T23:27:41Z",
  "status": "Active"
}
```

A content-addressed inventory of every file in the project with SHA-256 hashes, enabling tamper detection and version tracking.

---

# Part XIV: The Universal Narrative Service (UNS) — Explained

## 14.1 What is the UNS?

The UNS produces a human-readable markdown document for every solve run, stored as `uns_{timestamp}_{run_id}.md` in `.intelligence/.narratives/`. It is the "forensic record" of what the system did and why.

**Implemented in two places:**
- **Rust:** `ascent/engine/runtime/narrative_service.rs` — renders from `EpistemicTrace` data (15-act formal structure)
- **Python:** `courage/application/solve.py` — builds `self.nar` list inline during pipeline execution (the version used in practice)

The Python version generates the UNS that you actually see in the archive. The Rust version exists for Rust-native pipelines. The Python UNS writes markdown line-by-line as each pipeline act completes.

## 14.2 Act-by-Act Breakdown

### Act I: The Catalyst & Perception

**Code:** `solve.py:act_perception()` (line ~832)

Contains three sub-sections:

#### "Original Prompt"

The raw prompt text as submitted by the user. This is the verbatim input before any processing.

#### "Perceived Prompt"

**Code:** Lines 850-860 of solve.py

```python
self.geo = perceive(self.prompt)  # Rust: prompt_geometry.rs
```

| Metric | Origin | Meaning |
|--------|--------|---------|
| Class | `perceive()` → `PromptClass` | Classification: Definition, Question, Hostile, Command, etc. |
| Morphism | `perceive()` → `MorphismType` | What kind of map is being requested: Compute, Verify, Generate, Transform |
| Entropy | Shannon entropy of token distribution | Higher = more semantic complexity. Range [0, 1] |
| Coherence | Internal consistency metric | Higher = concepts agree with each other. Range [0, 1] |
| Decidability | 1 - Entropy | How algorithmically tractable. Higher = easier to decide |
| Hostility | Adversarial intent score | 0.0 = benign. >0.5 = potentially adversarial prompt injection |
| Status | Derived from entropy/coherence | CRYSTAL (pure), LIQUID (normal), NOISE (too disordered) |

**"Perceived Prompt" origin:** It comes from the Rust function `perceive()` in `ascent/theory/metas/meta_04/prompt_geometry.rs`. This function analyzes the prompt's token distribution, computes entropy and coherence, classifies intent, and returns the geometry.

#### "QUIP (System Injection)"

**Code:** Line 842 of solve.py

```python
self.quip = rs_out_prompt_verbose(self.prompt)
```

The QUIP is the system-level instruction block prepended to every LLM call. It tells Begemot (the generator LLM):
- What **morphism type** to produce (Compute, Verify, etc.)
- What **output type** to emit (expr, proof, code, etc.)
- What **kernel** to target (rust_synthesis, lean4, etc.)
- What **constraints** apply (sympy|no_chat, etc.)
- The **geometry** vector (entropy, coherence, decidability, hostility)
- The **status** (CRYSTAL/LIQUID/NOISE)
- A **fingerprint** (BLAKE3 hash for deduplication)

**Where is the QUIP's density matrix?** The QUIP XML block itself does NOT contain the density matrix.
The density matrix is computed separately by `sbe_density_matrix()` and displayed in the **SBE Density Matrix** section below QUIP.
The code at lines 862-870 explicitly strips out any `density_matrix:` lines from the QUIP to keep it compact:

```python
if "density_matrix:" in self.quip:
    quip_lines = self.quip.split("\n")
    quip_compact = "\n".join(
        line for line in quip_lines
        if not line.strip().startswith("density_matrix:")
    )
```

So the QUIP injection is the concise metadata, and the density matrix gets its own section.

#### "SBE Density Matrix"

**Code:** Line 874 of solve.py

```python
self.dm = json.loads(sbe_density_matrix(self.prompt, sbe_dim))
```

The `sbe_density_matrix()` Rust function (in `ascent/lambdas/l097/sbe/density_matrix.rs`) takes the **original prompt text** and a Hilbert space dimension (default 28, but in the example narrative the dimension is 364 because the prompt is long — the dimension equals the number of unique character/token bins).

**Dimension:** N x N where N = number of unique bins (characters + hash bins).

**"Diagonal (Character Probabilities)" — What are `h38`, `h77`, `h268`?**

The SBE constructs the density matrix using character/token frequencies. The diagonal entries represent:
- **Named bins** (`a`, `b`, ..., `_`): The normalized frequency of each ASCII character in the prompt. For example, `_` (underscore/space) at 0.2745 means 27.45% of the prompt is whitespace.
- **Hash bins** (`h38`, `h77`, `h268`): These are **overflow bins** for characters or n-grams that don't have a named ASCII label. The number is the hash bucket index in the Hilbert space. When the prompt contains multi-byte characters, special tokens, or structural patterns (like repeated keywords), they get hashed into numbered bins. `h268` at 0.0920 is likely a recurring structural pattern in the prompt (such as the `-->` arrow or the `where` keyword).

So the "Character Probabilities" are literally: what fraction of the prompt's information is carried by each character/pattern bin.

#### "Eigenvalue Spectrum (48 of 364 non-zero)"

The SBE performs eigendecomposition of the density matrix. "48 of 364 non-zero" means:
- 364 total dimensions in the Hilbert space
- Only 48 eigenvalues are above machine epsilon
- **316 dimensions are pure noise** (zero eigenvalue)
- The top eigenvalue (0.4518 = 45.2%) means nearly half the prompt's information is concentrated in one semantic direction (the dominant theme)

#### "Top Off-Diagonal Coherences"

These are the largest |rho_ij| for i != j (off-diagonal elements of the density matrix). They show which semantic bins are most strongly correlated:

| Entry | Meaning |
|-------|---------|
| `e→_` | 0.083 | The letter 'e' and whitespace are strongly correlated (common in English) |
| `h77→h268` | 0.080 | Two hash bins are correlated (likely structural patterns that co-occur) |
| `o→_` | 0.071 | Letter 'o' and whitespace |

High off-diagonal coherence means those bins "talk to each other" — they tend to appear in similar contexts within the prompt.

#### "Holographic Bulk Projection"

**Code:** Line 933 of solve.py

```python
holo = json.loads(courage_evaluate_holography(
    sign_oscillation, sbe_entropy, sbe_l1
))
```

An AdS/CFT-inspired lift from the boundary (prompt) to the bulk (semantic space):

| Metric | Formula | Meaning |
|--------|---------|---------|
| Curvature | `-entropy_bits` | Negative = the semantic space is hyperbolic (many directions). More negative = more complex. |
| Minimal Area | `4 * l1_coherence` | Ryu-Takayanagi surface. Higher = more information content. |
| Entanglement Entropy | `l1_coherence` | Cross-subsystem information. Same as L1 coherence. |

#### "Immune System Antibodies"

**Code:** Lines 945-990 of solve.py

```python
from anomalon_core import courage_load_antibodies
antibodies_json = courage_load_antibodies(
    str(compost_dir), str(ab_dir), self.fingerprint
)
```

The antibody system scans `.compost/*.json` files for past failure patterns associated with the same prompt fingerprint. Each failure mode that appeared 3+ times becomes an active antibody:

- **Suppress** antibodies tell the LLM what NOT to do (e.g., "no sorry", "no parse errors")
- **Enforce** antibodies tell the LLM what it MUST do (e.g., "all mathematics must be correct")

The `<IMMUNE>` XML block is injected into every LLM call as a compact constraint (approximately 30 tokens).

### Act II: The Retinue Debate

#### "Lefschetz Thimble Analysis"

**Code:** Lines 1055-1090 of solve.py

```python
from anomalon_core import courage_build_sign_field, lefschetz_from_sign_field
sign_field = courage_build_sign_field(best_code, sbe_dim)
lefschetz_json = lefschetz_from_sign_field(sign_field, n_seeds)
```

Builds a sign field (28-dim ±1 vector) from the Begemot output code, then finds critical points using the Lefschetz thimble engine. The results show:
- **Critical points**: Semantic directions that are saddle points (stable under perturbation)
- **Phase reduction**: How much the sign problem was reduced (0.0× = not at all)
- **Sign problem resolved**: Whether all signs were made consistent

#### "Everett Pre-Branching"

**Code:** Lines 1090-1120 of solve.py

```python
from anomalon_core import everett_branch_and_heal
ev_pre = json.loads(everett_branch_and_heal(sign_field, heal_sweeps))
```

The first (lightweight) Everett pass that creates initial branches from the sign field. This feeds into Begemot #2 (which gets a branch-specific hint).

### Act II & III: Geodesic PRM

#### "Maurer-Cartan Obstruction"

**Code:** Lines 1172-1200 of solve.py

```python
from anomalon_core import courage_evaluate_geodesic_prm
prm_json = courage_evaluate_geodesic_prm(h1_defect, purity, eigs_json)
```

The Geodesic PRM evaluates whether the solution has consistent internal geometry. The Maurer-Cartan equation is dα + ½[α,α] = 0 (flatness condition). When this fails:

```json
{"reason": "Maurer-Cartan Obstruction", "status": "Pruned", "value": 18.287}
```

- **"Pruned"** means the solution was rejected
- **Value 18.287** is the magnitude of the Maurer-Cartan defect (should be 0 for a consistent solution)
- **Why it's high:** The solution has internal contradictions — different parts of the code make incompatible assumptions

### Everett Amplification — Native Rust Pipeline

**Code:** Lines 1252-1340 of solve.py; Rust: `ascent/lambdas/l164/everett.rs`

#### "Branching Tree"

```
| Branch | Strategy | Flips | H¹ Defect | Born Amplitude | Status |
| `flip[21,22,26,...]→H¹=96` | edge | 42 | 96 | 1.0000 | WINNER |
```

**What "flip" means:** A flip is a sign reversal in the sign field. The sign field is a vector of ±1 values (one per semantic dimension). A "flip" at index 21 means: negate the sign at dimension 21. The Everett engine tries different combinations of flips to minimize H¹ (cohomological frustration).

**The integers in `flip[21,22,26,...]`:** These are **edge indices** in the sign field graph. Each index refers to an edge (bond) between two semantic dimensions. Flipping edge 21 means reversing the sign relationship between the two dimensions that edge 21 connects.

**"Strategy: edge":** The branching strategy used was edge-based flipping (as opposed to vertex-based or random).

**"H¹ Defect: 96":** After 42 flips, 96 edges are still frustrated (their signs are inconsistent with their neighbors). Started at 180, reduced to 96. This is not zero, so the branch is not coherent.

**"Born Amplitude: 1.0000":** Since there's only one branch, it gets all the probability. With multiple branches, amplitudes would be weighted by exp(-defect).

#### "Native Healing Loop (Rust)"

```
| Leaf | Initial H¹ | Final H¹ | Sweeps | Status |
| root/h180→178@e21/h1 | 96 | 96 | 0 | irreducible |
```

**The naming convention:** `root/h180→178@e21/h1` means:
- Started from `root` with H¹=180
- After edge flip e21, H¹ went from 180 to 178
- The `/h1` suffix is the node's hierarchy level
- Final H¹ was 96 after all branching
- **Sweeps: 0** means the healing loop couldn't find any beneficial vertex flips
- **"irreducible"** means no local gauge transformation can fix the remaining frustration — a fundamentally different approach is needed

#### "MCTS Coalgebraic Search"

```
Iterations: 100 | Nodes explored: 30 | Best H¹: 151 | Best reward: -13488.0
```

**What is MCTS here?** Monte Carlo Tree Search over the Everett branching space. It uses UCB1 selection and random rollouts to explore different flip sequences.

**"Best H¹ found: 151":** The best (lowest) H¹ achieved during MCTS was 151. Wait — this is HIGHER than the 96 from branching! This is because MCTS explores from scratch (different starting point than the greedy brancher).

**"Best reward: -13488.0":** The reward function is **negative H¹ squared** (or a similar penalty). The negative number means "this is a cost to be minimized." A reward of -13488 ≈ -(116)² or -(H¹)² for some configuration. Higher (less negative) is better.

**"Paths pruned (bisimulation): 0":** No paths were pruned by CDCL or bisimulation equivalence. This means every explored path was unique.

**"Topological loops: 0":** No cycles were detected in the search tree.

### Ring 3+ Escalation

Triggered when Everett finds no coherent branch (H¹ > 0).

#### "Ablation Study — Fragment Importance"

**Code:** Lines 1394-1420 of solve.py

```python
from anomalon_core import courage_ablation_study
ablation = json.loads(courage_ablation_study(eigs_json, sbe_dim))
```

Re-runs the SBE on the **Begemot output code** (not the original prompt) and classifies each eigenvalue:

| Classification | Threshold | Meaning |
|---------------|-----------|---------|
| Structural | λ > 0.15 | Core semantic component — removing it destroys the solution |
| Supporting | 0.02 ≤ λ ≤ 0.15 | Contributes but isn't essential |
| Decorative | λ < 0.02 | Noise — can be safely removed |
| Conflicting | λ < 0 | Internal contradiction (should not happen for valid density matrices) |

In the example: 1 Structural (0.9025), 1 Supporting (0.0269), 362 Decorative. This means the generated code is **dominated by a single semantic direction** — it's essentially one-dimensional in meaning.

#### "Orthonormal Rotation — Perpendicular Approach"

**Code:** Lines 1425-1440 of solve.py

```python
from anomalon_core import courage_rotation_hint
hint = json.loads(courage_rotation_hint(eigs_json))
```

Finds the 3 weakest dimensions and suggests perpendicular approach vectors from the CONCEPT_ANGLES[28] array. "Perpendicular" means: try a completely different direction than the current dominant eigenvalue.

### Collegial Healing Loop

#### "Why is the purity always hurting us?"

**Root cause:** The healing loop computes purity on the **healed code** (LLM output), NOT on the original prompt.

```python
# Round 0 baseline — computed on original Begemot best output
r0_dm = json.loads(self._sbe_fn(self.best, heal_sbe_dim))
r0_purity = r0_dm.get("purity", 0.0)  # e.g., 0.826

# Round 1 — computed on NEW LLM output after Koroviev/Woland critique
healed_dm = json.loads(self._sbe_fn(healed_code, heal_sbe_dim))
healed_purity = healed_dm.get("purity", 0.0)  # e.g., 0.360 — DROP!
```

**Why purity drops:**

1. **Different input → different density matrix.** The SBE constructs a density matrix from the text's character/token distribution. When the LLM regenerates code based on critiques, the new code has different character frequencies, different structure, and therefore a completely different density matrix.

2. **Incomplete LLM output.** In the example narrative, the healed code at Round 2 is truncated (the `apply` method is missing 3 match arms). The SBE sees this as a less structured, more entropic text — purity drops.

3. **The SBE measures text structure, not correctness.** Purity measures how concentrated the character distribution is. A well-structured, repetitive code pattern (like Begemot #1's systematic enum matching) has high purity. A truncated, fragmentary output has low purity because its character distribution is more uniform.

4. **The fundamental mismatch:** The healing loop uses SBE purity as a proxy for code quality, but SBE purity is a text-structural metric, not a semantic correctness metric. A truncated code snippet can have high purity (if it's internally consistent) or low purity (if it's a fragment). The system cannot distinguish "good short code" from "broken truncated code."

**The revert logic (lines 1762-1786):** When purity drops, the system reverts to `best_code_ever` but keeps cycling. If purity drops 2 rounds in a row, the loop stops. This prevents infinite deterioration but means the healing loop often terminates with the original (pre-healing) code.

### Act V: The Final Verdict & Act VI: The Intern's Report

#### "Failure Pattern Accumulation — Why only ANTIBODY ACTIVE showing?"

**Code:** Lines 2173-2181 of solve.py

The status thresholds are:
- **count >= 3** → "ANTIBODY ACTIVE" (failure pattern has been seen enough to trigger immune response)
- **count == 2** → "1 more → synthesis" (one more occurrence will activate an antibody)
- **count == 1** → "monitoring" (tracking but not acting)

In the example narrative, ALL displayed patterns have count >= 3 (parse_error: 23, H²: 9, H¹: 6, etc.). This means the system has been running long enough that all recurring failure patterns have already crossed the activation threshold. Low-frequency patterns (count 1-2) are either:
- Not present in this trace history
- Filtered out because only the top 10 motifs are displayed

The system shows top-10 by frequency, and when the trace history is mature (222 traces), even the 10th most common pattern likely has count >= 3. New/rare patterns don't make the top-10 cut.

---

# Appendix E: UNS Section-to-Code-File Map

| UNS Section | Python Code | Rust Code | Data Source |
|-------------|-------------|-----------|-------------|
| Act I: Original Prompt | `solve.py:832` | — | User input |
| Perceived Prompt | `solve.py:850-860` | `prompt_geometry.rs:perceive()` | `perceive()` return value |
| QUIP (System Injection) | `solve.py:842,869` | `prompt_geometry.rs:rs_out_prompt_verbose()` | Generated XML |
| SBE Density Matrix | `solve.py:874` | `sbe/density_matrix.rs:sbe_density_matrix()` | `sbe_density_matrix()` JSON |
| Diagonal (Char Probs) | `solve.py:900-909` | `sbe/density_matrix.rs` | `dm["diagonal"]` |
| Eigenvalue Spectrum | `solve.py:910-925` | `sbe/eigensolver.rs` | `dm["eigenvalues"]` |
| Off-Diagonal Coherences | `solve.py:926-940` | `sbe/density_matrix.rs` | `dm["top_off_diag"]` |
| Holographic Projection | `solve.py:933` | `courage_bridge.rs:courage_evaluate_holography()` | Computed from SBE values |
| Immune Antibodies | `solve.py:945-990` | `courage_bridge.rs:courage_load_antibodies()` | `.compost/*.json` |
| Begemot Output | `solve.py:1020-1050` | — | Gemini API response |
| Lefschetz Thimble | `solve.py:1055-1090` | `lefschetz_thimble.rs` | `lefschetz_from_sign_field()` |
| Everett Pre-Branch | `solve.py:1090-1120` | `everett.rs:py_everett_branch_and_heal()` | `everett_branch_and_heal()` |

---

# Appendix F: Textbook Changelog

This textbook is a living document that evolves with the Omega Engine codebase. This section tracks major updates.

## Sprint 324 (2026-03-24)

**Changes:**
- **Healing Loop Cap**: Updated Section 2.1.8 to reflect healing loop capped at 2 iterations (down from 3)
  - Reason: Prevent infinite loops and LLVM out-of-memory issues during compilation
  - New API: `heal_with_rounds(max_rounds: usize)` for configurable round limits
- **SBE Embedding Foundation**: Added `sbe_embedding.rs` module to Section 3.2 Ascent Tower
  - Location: `ascent/engine/reasoning/sbe_embedding.rs`
  - Status: Scaffolded with 3 passing tests at compile time

## Sprint 321 (2026-03-23)

**Major architectural changes:**

1. **PyO3 Bridge Expansion** (Section 2.2):
   - Added `render_narrative(trace_json)` — Rust is now single source of truth for 15-act narrative rendering
   - Added `py_compile_atp(source)` — `.atp` compilation accessible from Python without subprocess overhead
   - Added `compost_to_trace(compost_dir, output_path)` — Compost conversion directly callable from Python

2. **Infrastructure Layer Updates** (Section 3.1.4):
   - `toc_engine.rs`: TOC (Topology of Computation) compiler wired into PyO3. Exports `CompilationResult` with Betti numbers, Euler characteristic, verdict (diamond/coal), and obstructions.
   - `compost_conversion.rs`: New module for converting failed traces ("compost") into structured learning data. Replaces subprocess calls to `compost_to_trace` binary.

3. **Narrative System Unification**:
   - Python's `_write_narrative()` in `solve.py` marked deprecated
   - Python now forwards to Rust's `render_narrative()` for consistent output
   - Rust handles all 15 acts of the Universal Narrative Structure

**Rationale:** Sprint 321 focused on eliminating Python-Rust boundaries by moving more logic into the Rust kernel and exposing it via PyO3. This improves performance, testability, and maintainability.

## Sprint 321-0 (Clean Architecture Refactoring)

**Changes:**
- Omega Engine reorganized into 4-layer Clean Architecture (Section 3.1):
  - `oe_domain`: Core types (error, epistemic_trace, lift functor)
  - `oe_application`: Application logic (bounty_router, autopoietic lambdas)
  - `oe_adapters`: Bridges to external systems (Python PyO3, Lean4)
  - `oe_infrastructure`: Infrastructure services (config, toc_engine, compost_conversion, motif_mining)
- Dependency rule: Inner layers have no dependencies on outer layers
- Re-exports preserve backward compatibility for existing consumers

## Pre-Sprint 321

Initial textbook creation covering:
- Complete pipeline from English prompt to mathematical verdict
- SBE (Symmetry Breaking Engine) quantum-inspired computation
- QUIP (Quantum Universal Intermediate Protocol)
- Everett many-worlds proof search
- Compiler pipeline and proof solver
- Mathematical foundations

---

| PRM / Maurer-Cartan | `solve.py:1172-1200` | `courage_bridge.rs:courage_evaluate_geodesic_prm()` | PRM evaluation |
| Margarita Sandbox | `solve.py:1210-1240` | `courage_bridge.rs:courage_static_analysis()` | Regex checks |
| Everett Branching Tree | `solve.py:1252-1292` | `everett.rs` | Full DAG JSON |
| Native Healing Loop | `solve.py:1293-1318` | `everett.rs:enforce_stoquastic_leaves()` | Healing results |
| MCTS Search | `solve.py:1319-1328` | `everett.rs` (MCTS integration) | MCTS stats |
| Ablation Study | `solve.py:1394-1420` | `courage_bridge.rs:courage_ablation_study()` | Eigenvalue classification |
| Rotation Hint | `solve.py:1425-1440` | `courage_bridge.rs:courage_rotation_hint()` | CONCEPT_ANGLES[28] |
| Hamiltonian Antibodies | `solve.py:1445-1465` | `courage_bridge.rs:courage_hamiltonian_antibodies()` | Targeted constraints |
| Healing Loop | `solve.py:1595-1808` | — | Koroviev/Woland LLM + mini-SBE |
| Purity Trajectory | `solve.py:1800-1810` | — | `purity_history` list |
| Final Verdict | `solve.py:1850-1900` | — | Master LLM judgment |
| Intern's Report | `solve.py:2050-2200` | `narrative_service.rs:InternReport` | `unified_oe_trace.jsonl` |
| Failure Pattern Table | `solve.py:2134-2181` | `courage_bridge.rs:courage_motif_mining()` | Motif counts |

---

*This textbook was generated from a comprehensive analysis of the Anomalon codebase, tracing every function call, data transformation, and mathematical operation from the Python entry point through the Rust kernel and back.*
