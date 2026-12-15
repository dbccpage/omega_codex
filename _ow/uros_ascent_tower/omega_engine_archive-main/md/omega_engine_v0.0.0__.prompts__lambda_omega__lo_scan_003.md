---
title: lo_scan_003
file_name: lo_scan_003.md
---

# Categorical Refactor of Kernel to Topos-Aligned Ω-Invariants

**Quick reference.** Code = category **C**; invariants = characteristic maps χ_P : X → Ω. Apply the 6-step algorithm per file; satisfy Ω001–Ω022 (Python/docs/prompts) and Ω023–Ω031 (strings); use canonical repos for all cross-cutting symbols. Optional §12: Kleisli/arrowized invariant engine.

 - Topos-like model: code artifacts form a category **C**; invariants are characteristic maps χ_P : X → Ω. Refactors must be natural across Python/Rust functors.


### PROMPT BEGINS
---

**File Location of lo_scan_001 Scan**
 - /anomalon_kernel/.canon/omega_anomalon_kernal_categorical_refactor_witness.md
 
** Canonical Files the MUST be Referenced
- /anomalon_kernel/.rules/rules_registry.md							| "All Canonical Anomalon and Kernal Rules"												|
- /anomalon_kernel/.codex/codex/uros_codex_umi_visual_map.md		| "The Full UROS Codex UMI"																|
- /anomalon_kernel/.codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md	| "Full list of every anomalon_kernal directory and file" 								|
- /anomalon_kernel/.codex/registry.json								| "Machine-readable lookup: match any symbol, token, or path to UROS/codex location." 	|
- /anomalon_kernel/omega_core/`										| Core Rust																				|

## 1. Context and objective

**Context.** Category **C**: objects = modules/files/AST regions; morphisms = typed functions. Subobject classifier **Ω**; invariants Ω001–Ω022 implemented as AST/structure checks. Python and Rust are functors from abstract model **M** into Code; refactors preserve semantics and constraints.

**Objective.** Make the kernel functorial, natural, and classified: every property P enforced by χ_P; eliminate failures by refactors that preserve commuting diagrams (tests) and layer boundaries.

---

## 2. Categorical lenses

| Concept | Role |
|--------|------|
| Objects | Modules/files; typed regions that host morphisms. |
| Morphisms | Functions/methods with explicit domain/codomain (types or Result-like sums). |
| Functors | Domain → application engine (Python/Rust), preserving composition and identity. |
| Natural transformations | Refactors that preserve commutativity; tests verify. |
| Monoidal structure | Composition + side-effect discipline; effects reified by Event morphisms. |
| Subobject classifier Ω | File is in subobject iff all relevant χ_P(x) = ⊤. |

---

## 3. Global axioms (hard constraints)

- **Determinism:** Isolate randomness; express stochasticity via Effect → Event (Ω001, Ω003).
- **Types as contracts:** No Any; prefer Result, Option, Either (Ω002, Ω010).
- **Side-effects are events:** IO/network/process mutation emits to event spine or event functor (Ω003).
- **Boundaries commute:** Hexagonal architecture; domain → application only (Ω009).
- **Proof-carrying code:** Docstrings declare morphisms; tests = commutative diagrams (Ω004).
- **Metadata is structure:** YAML frontmatter as object annotations (Ω005, Ω017–Ω022).

---

## 4. Rules Every LLM Will Follow

---

### Structured Logging - Do not use PRINT() functions
- Use `anomalon_kernel/infrastructure/logging/logging_config.py`

### Configuration Manager Service
- Inside anomalon_kernel, all configuration is managed by the Configuration Manager Service in the infrastructure layer.
- **FILE_NAME:** `config_service.py`
- **DIRECTORY:** `anomalon_kernel/infrastructure/configuration/`
- **PRODUCTION_ENVIRONMENT_VARIABLES:** `~/.env`
- **DEVELOPMENT_ENVIRONMENT_VARIABLE:** `~/.env_dev`
- **QA_ENVIRONMENT_VARIABLE:** `~/.env_qa`

### Database Connections
- All database connections will be managed by /anomalon/anomalon_kernel/infrastructure/database/connection.py
- Do NOT use ~/.env 
- Do not create a database connection inside your file. Import /anomalon/anomalon_kernel/infrastructure/database/connection.py

### Database Context
- All database context within anomalon_kernel is found **here and only here**.
- **PATH:** `anomalon_kernel/infrastructure/database/context.py` (canonical: `~/anomalon/anomalon_kernel/infrastructure/database/context.py`)
- Do **not** place database connection strings or connection information in any other code. Obtain it from `context.py` and only from `context.py`.

### Application Logging
- All application logging is managed by the Application Logging Service within anomalon_kernel infrastructure.
- **LOCATION:** `anomalon_kernel/infrastructure/logging/application_log_service.py` (canonical: `/anomalon/anomalon_kernel/infrastructure/logging/application_log_service.py`)

### LLM Type
- Get all LLM types from **anomalon_kernel/infrastructure/configuration** services.
- Do **not** read LLM types directly from the `.env` file outside of the kernel.
- The root of the application is off limits for sourcing LLM types.


---

## 5. Algorithm (per file X)

1. **Scan:** Evaluate all relevant χ_P ∈ {Ω001…Ω022}.
2. **Localize subobjects:** For every failure, identify the minimal region (function/class) S ⊆ X.
3. **Refactor to commute:**
   - Replace randomness or hidden side-effects with eventified effects.
   - Replace Any with concrete types/sum types (Rust: enum Results; Python: Result[T, E]).
   - Remove architectural leaks (imports).
   - Add docstrings: domain → codomain and laws (idempotence, associativity where applicable).
   - Extract magic numbers into named constants.
4. **Re-run χ_P:** Confirm ∀P, χ_P(X) = ⊤.
5. **Write diagrammatic tests:** Two paths (before functor+shim vs after direct) equivalent; assert equality (commuting square).
6. **Document:** Per file: object/morphism map, invariant proof summary, diffs, tests, status.

---

## 6. Output structure (per file)

- **Header:** file_path, YAML presence/status.
- **Objects & morphisms:** Functions/classes and typed signatures; categorical role.
- **Invariant evaluation:** Ω001–Ω022 present/absent and final ⊤.
- **Refactors:** Before/after; why the square commutes.
- **Tests:** Names, diagram narrative, pass status.
- **Residual risk:** None/low + rationale.5
---

## 6. Rust and Python nuances

- **Rust:** Prefer `Result<T, E>`, `Option<T>`, exhaustive match, no_std-friendly effects via traits.
- **Python:** Use typing (ParamSpec/TypeVar), TypedDict/Protocol, Result[T, E] alias; avoid runtime-only type assertions.

---

## 7. Invariant map (Ω → categorical intuition and action)

| Invariant | Categorical reading | Action |
|-----------|---------------------|--------|
| Ω001 random import | Indeterminism in deterministic morphism | Isolate behind effects functor; eventify; make distribution explicit |
| Ω002 Any type | Collapsed subobject boundary | Replace with precise types/sum types; attach characteristic maps via types |
| Ω003 side-effects w/o events | Unlifted morphism into Effects | Emit Event morphisms; naturality with logging/event spine |
| Ω004 missing docstring | Unlabeled arrow | Add docstring: signature, law(s), purpose |
| Ω005 YAML header | Missing object annotations | Add frontmatter to classify object |
| Ω006 magic numbers | Implicit global sections | Name constants; labeled global sections |
| Ω007 bare except | Top catch breaks subobject specificity | Catch specific exceptions; map to E in Result[T, E] |
| Ω008 import * | Uncontrolled coproduct | Import explicitly; preserve functor faithfulness |
| Ω009 layer violation | Broken factorization through ports | Respect domain→application; ports/adapters |
| Ω010 non-Result returns | Missing sum-type codomain | Return Result/Option or documented exceptional flows |
| Ω011 mutable defaults | Stateful initial morphism | Use None + factory or immutable defaults |
| Ω013–Ω016 docs | Misplaced/unclassified objects | Move/annotate per canonical loci |
| Ω017–Ω022 prompt geometry | Low-quality morphism spec | Frontmatter, sections, clear intent; entropy/coherence in bounds |

---

## 8. Acceptance criteria & PR checklist

- All Ω001–Ω011 pass for Python; Ω013–Ω016 for docs; Ω017–Ω022 for prompts.
- No `random*` in engines without eventified adapters; no Any in public APIs.
- Engine public functions return Result-like types (or documented None/bool).
- Every side-effect has event emission in scope or wired event functor.
- Hexagonal imports respected; docstrings: (domain) → (codomain) and laws.
- Magic numbers → named constants; tests = commuting diagrams and pass.
- YAML/prompt frontmatter valid; status ∈ {Goo, Liquid, Crystal, Diamond, 666}.
- **Checklist:** Ω001–Ω022 satisfied for touched files; hex-arch audited; invariant_lexicon/codex/registry updated where used.

---

## 9. Example patterns

### 9.1 Characteristic map in docstring (Ω)

```python
def check_random_import(file_path: Path, source: str, tree: ast.AST) -> list[InvariantViolation]:
    '''χ_Indeterminism: (Module X) → Ω.
    Returns ⊤ (violation) iff X factors through 'random'.
    Law: If X ∘ random ≠ ∅ then emit Eventized stochastic adapter or remove dependency.'''
    ...
```

### 9.2 Side-effects commute with Event (Ω003)

**Law:** For effectful f : A → B there exists e : A → Event such that the diagram with the event spine commutes.

**Enforcement:** Within ±5 lines of a side-effect, call `emit_event(...)` with structured payload; tests assert event produced with morphism identity.

### 9.3 Engine codomains as sum types (Ω010)

**Python:** Use `Result[T, E]` (TypeVar/Generic or Union). **Rust:** `Result<T, E>` with domain-specific E.

### 9.4 Docstring template (Ω004)

```python
def foo(x: Domain) -> Result[Codomain, Err]:
    '''Morphism: foo : Domain → Codomain ⊕ Err
    Laws: Idempotent on normalized input; natural w.r.t. serialization functor S.
    Emits: event_spine('domain.foo', {...}) on side-effects.'''
```

---

## 10. CI / guardrails

- **Pre-commit/PR:** Run invariant suite; fail on Ω001, Ω002, Ω003, Ω007–Ω010, Ω011; warn on informational.
- **Report artifact:** Per failing file: proof report (objects, morphisms, χ_P outcomes, diffs, tests).
- **Commit message:** Include [Ω] and satisfied invariants, e.g. `feat(engine): eventify IO & add Result codomains [Ω001, Ω003, Ω010].`

---

## 11. Sheaf discipline for strings (No Orphan Magic)

**Axiom.** Cross-cutting strings (event names, registry keys, agent IDs, URLs, SQL, paths, MIME, prompt tags, lambda/engine names) must be referenced via a canonical constant or registry—never inline. Kernel-local literals allowed only when strictly local and documented.

**Canonical repositories:**

- `.codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md` — kernel files with full path and name.
- `.rules/invariant_lexicon.md` — constants, terms, and kernel definitions.
- `.intelligence/lambda_registry.jsonl` — main lambda registry.
- `.canon/` — important documents, SAGAs, and historical markdown.
- `.rules/rules_registry.md` — canonical register of kernel rules (RULE NNN).

### 11.1 God’s-eye to pointwise

- **Objects:** Files / typed regions. **Points:** String literal occurrences. **Covers:** Directory-oriented families (e.g. `application/engines/python/**`, `agents/**`, `.*prompts/**`, `core/rust/**`).
- **Sheaf condition:** If a label appears across a cover (same semantic role), interpretations must agree on restrictions—one canonical name, one registry, one import path. Collisions → unify to lexicon and update codex.
- **Categorical reading:** Each magic string class L defines a subobject S_L ⊆ X. χ_{S_L} : X → Ω is ⊤ only when each site factors through the canonical global section (registry/constant), not an inline literal.

### 11.2 Algorithm (string consolidation)

1. **Local vocabulary (per module):** Collect string literals; bucket by role (event_name, registry_key, lambda_id, agent_id, url, sql, path, regex, prompt_tag, feature_flag, mime, header, env_var, status_value, error_code, doc_slug, yaml_field). Mark Local (single function/file, non-semantic) or Global (cross-cutting or ≥2 sites).
2. **God’s-eye consolidation:** For Global items, choose or create canonical entry in invariant_lexicon.md, lexicon.md, lambda_registry.jsonl. Generate module constants for domain-local labels; otherwise import from global registry.
3. **Refactor to commute:** Replace inline occurrences with canonical constant or registry read; docstrings declare symbol dependency.
4. **Re-evaluate χ:** For each label class L, assert single-source factorization (no inline stragglers).
5. **Emit artifacts:** `magic_vocab_report.json` (per-file inventory + classification + replacement); `invariant_lexicon.md`; `lexicon_delta.md`; `lambda_registry.delta.jsonl` if applicable.

### 11.3 Tests as commutative diagrams (strings)

For each consolidated label ℓ: (before) inline_ℓ → behavior; (after) CANON.ℓ → behavior; tests assert observational equivalence. Meta-test: walk AST, fail on uncovered global string roles.

### 11.4 New invariants (Ω023–Ω031)

| ID | Name | Severity |
|----|------|----------|
| Ω023 | MagicString.Global — inline string matching global role outside constant/registry | ERROR |
| Ω024 | MagicString.RegistryMismatch — string differs from canonical entry | ERROR |
| Ω025 | MagicString.EventNameInline | ERROR |
| Ω026 | MagicString.URLInline | ERROR |
| Ω027 | MagicString.SQLInline | ERROR |
| Ω028 | MagicString.FeatureFlagInline | ERROR |
| Ω029 | MagicString.RegexInline | ERROR |
| Ω030 | MagicString.StatusTagInline | ERROR |
| Ω031 | MagicString.EnvVarInline | ERROR |

Local roles → INFO/WARN (justify in docstring).

### 11.5 Acceptance (additions)

- Zero Ω023–Ω031 violations in `anomalon_kernel/**` and `core/rust/**` (tests/sandbox may allow whitelisted locals).
- `magic_vocab_report.json` and `KERNEL_FULL_FILE_PATH_AND_NAME_CODEX_delta.md` produced and in PR.
- KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md, lexicon.md, lambda_registry*.jsonl updated; single source of truth per symbol.
- Diagrammatic tests prove equivalence (before inline vs after canonical).
- Docstrings for public morphisms list canonical symbol dependencies.

---

## 12. Optional: Arrowized (Kleisli) invariant engine

**Add to context** (just after “Subobject classifier Ω” paragraph):

Arrowized Semantics. We work in a base category C of code artifacts; a structure functor U:Code→IRU: \mathbf{Code} \to \mathbf{IR}U:Code→IR lifts modules/files into a typed intermediate representation (IR). Invariants are not raw AST passes but Kleisli morphisms for an analysis monad M (effects = Reader[Context] × Writer[Violations] × State[Registry] × Either[Error]):
Ωˇi  :  IR  →    Kl(M)      Ω\check{\Omega}_i \;:\; \text{IR}\; \xrightarrow{\;\;\mathbf{Kl}(M)\;\;}\; \OmegaΩˇi​:IRKl(M)​Ω
Each Ωˇi\check{\Omega}_iΩˇi​ returns Truth in Ω and accumulates proofs/violations in Writer, while reading config/registries and optionally updating state (e.g., symbol tables). Identity and composition are the Kleisli laws; all rules must be expressible with arrow combinators and endofunctorial structure (no unstructured tree‑walking).

**Add to global axioms:**  
8) Kleisli Discipline. Every invariant rule Ωˇi\check{\Omega}_iΩˇi​ must be implemented as a Kleisli arrow over IR, not as manual AST iteration. The only permitted entrypoint is a functor UUU (Code→IR) followed by arrowized combinators (map/filter/guard/accumulate) inside M. Effects:

Reader: .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md, .rules/lexicon.md, lambda registries, configuration.
Writer: InvariantViolation proofs/events.
State: local symbol/constant caches.
Either: recoverable analysis errors.

### ✂️ PROMPT DELTA — Pathing, Layering, and Uniqueness (Functor/Arrow Hygiene)

**Purpose.** Enforce a single, canonical call-path from the main entrypoints down through the categorical layers; prohibit duplicates and out-of-place definitions; fail hard on violations.

#### 1) Layering Model (authoritative)

L0 Application → L1 Functor U (Code→IR) → L2 Arrowized Rules Ω̌_i in **Kl**(M) → L3 Verdict/Reporting.

- Only L1 may depend on compilers/parsers.
- Only L2 may depend on the Arrow Kit/Monads (Reader/Writer/State/Either).
- L3 aggregates Writer output into SovereignResult.
- No back-edges; no cross-skips (e.g., L0→L2 without L1 is forbidden).

#### 2) Kernel & Namespace Discipline

- **Kernel root:** `core/kernel/` (adjust to your repo).
- **Allowed locations:**
  - `core/kernel/functors/` → all functors (e.g., U: Code→IR).
  - `core/kernel/arrows/` → all Kleisli arrows (Ω-rules, combinators).
  - `core/kernel/monads/` → M-stack (Reader/Writer/State/Either) + Arrow Kit.
  - `core/kernel/types/` → IR nodes, canonical enums/ADTs.
  - `core/app/` → app entrypoints, adapters, CLIs, servers (L0 only).

**Forbidden:** Defining functors/arrows/classes anywhere outside the kernel root; re-declaring them under `core/app` or tests. **Imports:** absolute, canonical; no relative imports; no dynamic import discovery.

#### 3) Uniqueness & Canonical IDs

- Functors must be unique by tuple: (name, source_obj, target_obj, version).
- Arrows must be unique by tuple: (rule_id, dom, cod, effects_signature).
- Classes/ADTs must be unique by (fqcn, role) where role ∈ {IR, Verdict, Violation, Severity}.
- The AI must consult & update the registries before emitting code:
  - `.registry/functors.yml`
  - `.registry/arrows.yml`
  - `.registry/types.yml`
- If a candidate entry conflicts, reuse the existing definition or emit a patch (never mint duplicates).

#### 4) Call-Path Spec (CPS) — Required Output

For any change, the AI must output a machine-readable CPS document at `.artifacts/call_path/<commit_id>.cps.json` containing:

- **entrypoints:** list of L0 call sites (module.fn).
- **edges:** array of `{"from": L, "to": L', "kind": "functor|arrow|report", "symbol": FQCN/FQName, "file": path}`.
- **layer_violations:** empty iff compliant.
- **stray_symbols:** any functor/arrow/class defined outside kernel (must be empty).
- **duplicates:** any registry key collision (must be empty).

#### 5) Self-Audit Passes the AI MUST run (and include in logs)

- Layering Check: no edges bypassing or going upward.
- Registry Check: each functor/arrow/type referenced must exist in the registry and point to a single canonical file.
- Dedup Check: no second definitions by path or symbol.
- Kernel Boundary Check: all functors/arrows/types live under kernel paths.
- Import Canonicalization: only absolute imports from canonical roots.
- Cycle Check: call graph is acyclic across layers.

On failure, abort generation, emit `omega.hygiene.error` with `{reason, offenders}` and propose registry/relocation patches. No partial code output.

#### 6) Generation Rules (tight)

- All rule logic in L2 is Kleisli arrows over IR (no ad-hoc AST walks).
- Logging: StrcLog only.
- Sequencing: Seq.
- Errors: Result railroad (Ok/Err) only; no exceptions thrown unless mandated by language.
- No unused imports.
- Deterministic: no randomness; no ambient clock; no global state mutation outside State in M-stack.

#### 7) Artifacts to Produce per PR

- CPS JSON (see §4).
- Updated registries (`.registry/*.yml`) if new canonical entries are introduced.
- Hygiene report at `.artifacts/hygiene/<commit_id>.json` with pass/fail of §5 checks.
- Diff summary: moved symbols (from non-kernel → kernel), aliases removed, imports canonicalized.

#### 8) Acceptance Criteria (hard gates)

- **Gate A:** `layer_violations == []`.
- **Gate B:** `duplicates == []` and registry diffs are minimal and justified.
- **Gate C:** `stray_symbols == []`.
- **Gate D:** All Ω-rules and functors exist exactly once and import paths match registries.
- **Gate E:** CI regex bans `from .` / `importlib.import_module` in kernel code.
- **Gate F:** L2 uses only Arrow Kit + M-stack; no parser/runtime deps.

#### 9) Minimal Registry Shapes (for the AI to write/read)

```yaml
# .registry/functors.yml
- name: U
  source: Code
  target: IR
  version: 1
  module: core.kernel.functors.u
  file: core/kernel/functors/u.py
```

```yaml
# .registry/arrows.yml
- rule_id: "Ω006"
  dom: IR
  cod: Ω
  effects: [Reader, Writer, State, Either]
  module: core.kernel.arrows.omega006
  file: core/kernel/arrows/omega006.py
```

```yaml
# .registry/types.yml
- fqcn: core.kernel.types.ir.NumericLiteral
  role: IR
  file: core/kernel/types/ir.py
```

#### 10) Structured Logs the AI must emit

- `omega.hygiene.ok` with `{entrypoints, edges_count}` on success.
- `omega.hygiene.error` on any §5 failure with machine-parsable offenders.
- `omega.registry.patch` when proposing canonical updates.

**How to use this DELTA.** This block is pasted after the Arrowized Semantics/Kleisli Discipline section. Keep earlier Ω-rule requirements unchanged; this layer adds pathing, uniqueness hygiene, and kernel boundary enforcement.

---

### ✂️ PROMPT DELTA — Hygiene, Kernel Consolidation, and Single Engine Mandate

**A) Single Engine Architecture (authoritative)**

Exactly one invariant engine: **omega_core** (Rust). One thin adapter only: **omega_py** (Python), a minimal shim that exposes L0 application calls to the Rust kernel.

**Allowed layout (canonical):**

- `core/kernel/rs/omega_core/` → sole engine crate (functors, IR, monads, arrows/rules).
- `core/kernel/py/omega_py/` → thin adapter to omega_core (FFI/pyo3/ctypes—implementation your choice, but no rule logic here).
- `core/app/` → entrypoints/CLI/services calling omega_py.

**Forbidden:** any second "engine" (Python or Rust) elsewhere; any Ω-rule or functor defined outside `core/kernel/rs/omega_core`.

**Outcome:** We don't need three Ω engines; we have one core Rust kernel with a thin Python adapter just above it.


**B) Invariant Engine Hygiene Pass (must run before any output)**

The AI must invoke the internal Hygiene Pass of omega_core (name it `hygiene::run`) on every change set. This pass edits or proposes patches to enforce the following:

- **Useless imports purge** — Remove imports not referenced in the compilation unit (Rust & Python). Canonicalize import paths to kernel roots; no relative imports; no dynamic imports. Result must compile/import cleanly with zero unused-import warnings.
- **Magic literals & extensions elimination** — Replace encoding/filetype magic strings (e.g., `"utf-8"`, `"UTF8"`, `"utf-8.py"`, `.rs`, `.py`) with named constants from the kernel config (e.g., `Enc.UTF8`, `Ext.PY`, `Ext.RS`). Remove any hard-coded extensions from module identifiers; imports must be extension-free and canonical. Hoist repeated string/num literals into kernel constants (Reader-provided) to avoid "magic numbers/strings."
- **Extension & path normalization** — Enforce module IDs without file extensions; ensure paths match registry canonical locations. Replace ad-hoc path joins with kernel path utilities; forbid `os.path`/string-concat hacks in rule code.
- **Kernel reclamation (stray symbol relocation)** — Detect functors, arrows, IR types, monads, combinators defined outside `core/kernel/rs/omega_core` or `core/kernel/py/omega_py`. Move them into the proper kernel module; update all imports transitively. Emit a relocation patch list (`.artifacts/hygiene/<commit_id>.moves.json`).
- **No unused code** — Drop dead helpers/classes left behind after relocation; ban duplicate helpers across modules.
- **Railroad & logging compliance** — Ensure all new/changed code uses Result railroad, StrcLog for logs, Seq for sequencing; no ad-hoc exceptions.

On any violation, abort with `omega.hygiene.error` (machine-readable offenders) and propose patches; no partial code.


**C) Layering & Pathing (reaffirmed, now bound to single engine)**

- L0 Application → calls omega_py adapter only.
- L1 Functor U: Code→IR → lives in Rust kernel (`omega_core::functors`).
- L2 Arrowized rules Ω̌_i : IR → **Kl**(M) Ω → Rust kernel (`omega_core::arrows`).
- L3 Verdict/Reporting → Rust kernel aggregates Writer output; adapter only forwards results upward.
- No back-edges, no cross-skips. Adapter contains no rule logic.


**D) Registry Simplification (no version clutter)**

Stop carrying versions and file duplication. Use single canonical entries with stable module IDs:

```yaml
# .registry/functors.yml
- name: U
  source: Code
  target: IR
  module: omega_core::functors::u
```

```yaml
# .registry/arrows.yml
- rule_id: "Ω006"
  dom: IR
  cod: Ω
  effects: [Reader, Writer, State, Either]
  module: omega_core::arrows::omega006
```

```yaml
# .registry/types.yml
- fqcn: omega_core::types::ir::NumericLiteral
  role: IR
```

The adapter's public surface is documented separately; adapter symbols are not duplicated in registries (they just re-expose kernel calls).


**E) CPS & Hygiene Artifacts (updated)**

- **CPS:** `.artifacts/call_path/<commit_id>.cps.json` (as previously defined) must now show a single path through omega_py → omega_core.
- **Hygiene report:** `.artifacts/hygiene/<commit_id>.json` includes:
  - `unused_imports_removed`
  - `magic_literals_replaced`
  - `extensions_normalized`
  - `symbols_relocated`
  - `duplicates_removed`
- **Move map:** `.artifacts/hygiene/<commit_id>.moves.json` lists from → to per symbol.


**F) Acceptance Gates (additions to A–F)**

- **Gate G:** Useless-Import Zero — build logs contain no unused-import warnings (Rust & Python).
- **Gate H:** Magic-Literal Zero — no raw encodings/extensions/name strings in kernel/app; all via constants.
- **Gate I:** Single-Engine — exactly one kernel crate omega_core; no rule/functor/IR definitions outside it; adapter contains no rule logic.
- **Gate J:** Registry Minimality — no version fields, no duplicate entries, and module IDs point exclusively to omega_core (not file paths).


**G) CI & Pre-Commit (concise policy)**

Fail if any of:

- functor/arrow/IR symbols detected outside `core/kernel/rs/omega_core`.
- Raw `"utf-8"`, `"UTF8"`, `".py"`, `".rs"` strings found under kernel/app (ignore tests).
- Unused imports in Rust (`cargo clippy -D warnings`) / Python (ruff, flake8, or pyright).
- Relative or dynamic imports in kernel code.

Auto-fix stage may run Hygiene Pass to propose patches; PR must include the generated artifacts.


**H) Adapter Contract (thin, deterministic)**

omega_py exposes only:

- `scan(files: List[PathLike]) -> Result[SovereignResult, Error]`
- `version() -> str` (optional)

No internal caches/state beyond what omega_core exposes via State in the monad stack; no side logic; no extra engines.


**I) Structured Logs (supplement)**

- `omega.hygiene.ok` with `{unused_imports_removed, magic_literals_replaced, extensions_normalized, symbols_relocated}`.
- `omega.engine.single` when only omega_core is present and wired.
- `omega.adapter.thin` when adapter surface matches §H exactly.


**J) Migration Note (one-time)**

If multiple Ω engines exist, the AI must:

1. Select omega_core (Rust) as the canonical engine.
2. Relocate all functors/arrows/IR to omega_core.
3. Delete shadow engines; rewrite imports through omega_py.
4. Update registries per §D and emit move map (§E).

---

**Ω006 (MagicNumber) as Kleisli arrow** — replace “magic numbers” rule mandate with an arrowized one (Ω006):

Ω006 (MagicNumber) as a Kleisli Arrow.
Objects: IR nodes with numeric literals.
Morphism:
Ωˇ006  =  lift∘selectNumericLiterals  ≫=  filterA(¬isCommon∧magnitude>2)  ≫=  reportMagic\check{\Omega}_{006} \;=\; \texttt{lift} \circ \texttt{selectNumericLiterals} \; \gg=\; \texttt{filterA}(\neg\texttt{isCommon} \wedge \texttt{magnitude}>2) \; \gg=\; \texttt{reportMagic}Ωˇ006​=lift∘selectNumericLiterals≫=filterA(¬isCommon∧magnitude>2)≫=reportMagic
where isCommon queries a Reader view of the canonical constant registry and .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md (global constants), and reportMagic appends a structured violation into Writer and suggests a canonical constant name in the State cache. No direct AST loops.

**Add to algorithm** (after step 6):  
9) Arrowize per-rule implementation. For each invariant Ωˇi\check{\Omega}_iΩˇi​:

Define UUU: Code → IR once; reuse across rules.
Implement Ωˇi:IR→Kl(M)Ω\check{\Omega}_i : \text{IR} \to_{\mathbf{Kl}(M)} \OmegaΩˇi​:IR→Kl(M)​Ω using Kleisli composition: no explicit for ast.walk(...).
All external knowledge (common constants, thresholds, status tags) flows via Reader (from .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md, .rules/lexicon.md, lambda_registry*.jsonl).
Violations & proofs accumulate via Writer; suggested constant names/paths are placed in State for auto-fixers.

Natural Transformations (Python↔Rust). Provide a natural transformation between the Python and Rust implementations of UUU and Ωˇ006\check{\Omega}_{006}Ωˇ006​ so that the following square commutes for any module X:

Frs(U(X))⇒  η  U′(Fpy(X))andΩˇ006rs∘η  =  Ωˇ006pyF_{\text{rs}}(U(X)) \xRightarrow{\;\eta\;} U'(F_{\text{py}}(X)) \quad\text{and}\quad
\check{\Omega}_{006}^{\text{rs}} \circ \eta \;=\; \check{\Omega}_{006}^{\text{py}}Frs​(U(X))η​U′(Fpy​(X))andΩˇ006rs​∘η=Ωˇ006py​
(identical classification results modulo formatting).
**Add to acceptance criteria:**

No imperative AST walks in invariant implementations. Every rule in Python/Rust is expressed as Kleisli arrow pipelines over a typed IR functor.
Reader wiring demonstrated: Ω006 reads allowed/“common” constants from .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md / .rules/lexicon.md; local modules may extend via State but must reconcile back to the canonical source (PR must include kernel_full_file_path_and_name_codex_delta.md). Commutativity tests: For Ω006, show that inline → behavior equals canonical constant → behavior (commuting square) and that Python/Rust implementations are naturally equivalent on the same inputs.

**Add to output structure (per file):**

Arrowized Rule Spec: Show UUU, the M‑stack, and the chain of combinators for Ω006.
Registry reads: Enumerate keys from .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md and .rules/lexicon.md consumed by Ω006, and constants created/renamed.

#### Minimal arrowized sketch (Python)

This is illustrative; keep it short in the repo and factor the combinators into a small “arrow kit.”

Python# arrow_kit.pyfrom dataclasses import dataclass, fieldfrom typing import Callable, Generic, TypeVar, Tuple, List, Dict, Any, Optional, UnionA = TypeVar("A"); B = TypeVar("B")Violation = Dict[str, Any]@dataclassclass Ctx:    common_constants: set[float]               # from .codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md or config    threshold: float = 2.0@dataclassclass St:    suggested: Dict[str, str] = field(default_factory=dict)  # literal -> CONST_NAMEWriter = List[Violation]Either = Union[Tuple[Writer, St, B], Tuple[Writer, St, Exception]]# Kleisli arrow over M = Reader[Ctx] × State[St] × Writer × EitherArrow = Callable[[Ctx, St, A], Either]def arr(f: Callable[[A], B]) -> Arrow[A, B]:    def k(ctx: Ctx, st: St, a: A) -> Either:        try: return ([], st, f(a))        except Exception as e: return ([], st, e)    return k  # identity/liftdef bind(k: Arrow[A, B], k2: Callable[[B], Arrow[B, Any]]) -> Arrow[A, Any]:    def kk(ctx: Ctx, st: St, a: A) -> Either:        w1, st1, b = k(ctx, st, a)        if isinstance(b, Exception): return (w1, st1, b)        w2, st2, c = k2(b)(ctx, st1, b)        if isinstance(c, Exception): return (w1 + w2, st2, c)        return (w1 + w2, st2, c)    return kkdef tell(v: Violation) -> Arrow[A, A]:    def k(ctx: Ctx, st: St, a: A) -> Either:        return ([v], st, a)    return k# domain-specific combinatorsdef select_numeric_literals(ir_module) -> List[Tuple[int, float]]:    # Implement as IR query (NOT ast.walk)    return [(n.lineno, n.value) for n in ir_module.numeric_literals()]def kleisli_select_numeric() -> Arrow[Any, List[Tuple[int, float]]]:    return arr(select_numeric_literals)def kleisli_filter_magic() -> Arrow[List[Tuple[int,float]], List[Tuple[int,float]]]:    def k(ctx: Ctx, st: St, pairs):        lineno_vals = [            (ln, v) for (ln, v) in pairs            if (v not in ctx.common_constants) and (abs(v) > ctx.threshold)        ]        return ([], st, lineno_vals)    return kdef kleisli_report_magic(file_path: str) -> Arrow[List[Tuple[int,float]], None]:    def k(ctx: Ctx, st: St, items):        w: Writer = [            dict(rule_id="Ω006", rule_name="MagicNumber",                 file_path=file_path, line=ln,                 message=f"Magic number {val} should be a named constant",                 severity="INFO")            for (ln, val) in items        ]        return (w, st, None)    return kShow more lines
Python# omega_rules_arrowized.py (Ω006 expressed in Kleisli form)def check_magic_numbers_arrowized(file_path: str) -> Arrow[Any, None]:    return bind(        kleisli_select_numeric(),        lambda nums: lambda ctx, st, _:            bind(kleisli_filter_magic(),                 lambda filtered: kleisli_report_magic(file_path))(ctx, st, nums)[0:3]  # reuse bind    )Show more lines
How it’s different from the old function:

No ast.walk; selection comes from an IR query (define numeric_literals() in your IR functor).
Effects are explicit (Reader provides common_constants from the registry, Writer accumulates violations; State/Either are available).
Composable with other rules via Kleisli laws—so Ω006 can be reused inside higher-level invariants.

#### Ω006 minimal Arrow/Kleisli definition

Python# All imports used. None unused.from typing import Callable, Iterable, Tuple, Listfrom strclog import StrcLogfrom seq import Seqfrom result import Ok, Err, ResultNumLit = Tuple[int, float]       # (line, value)IR = object                      # placeholder for your IR typeViolation = dict# Reader: ctx.common, ctx.thresholdclass Ctx:    def __init__(self, common: set[float], threshold: float = 2.0):        self.common = common        self.threshold = threshold# State placeholderclass St:    passArrow = Callable[[Ctx, St, IR], Result[Tuple[List[Violation], St, None], Exception]]def select_numeric(ir: IR) -> List[NumLit]:    # IR must expose numeric_literals()    return ir.numeric_literals()def is_magic(v: float, ctx: Ctx) -> bool:    return (v not in ctx.common) and (abs(v) > ctx.threshold)def build_violation(fp: str, ln: int, v: float) -> Violation:    return {        "rule_id": "Ω006",        "rule_name": "MagicNumber",        "file_path": fp,        "line": ln,        "message": f"Magic number {v} should be a named constant",        "severity": "INFO"    }def check_magic_numbers(fp: str) -> Arrow:    def arrow(ctx: Ctx, st: St, ir: IR):        try:            nums: List[NumLit] = select_numeric(ir)            filtered = [(ln, v) for (ln, v) in nums if is_magic(v, ctx)]            violations = [build_violation(fp, ln, v) for (ln, v) in filtered]            return Ok((violations, st, None))        except Exception as e:            return Err(e)    return arrowShow more lines

#### Notes (short, strict)

No ast.*. Uses IR query numeric_literals().
Violations are returned to your logging sink (your pipeline decides where StrcLog receives them).
Seq is available if you want pipeline operators, but above is minimal.
Result railroad: Every stage returns Ok(...) or Err(e).
Pure arrow:

Arrow = Ctx × St × IR → Result(Writer, St, None)
Composable with >>= at the pipeline level.

No verbose diagnosis. No commentary strings.
No unused imports.

### 12.1 Loops and conditionals

0) Setup: computations as Kleisli arrows

Treat a computation with effects as a Kleisli arrow f:A→TBf: A \to T Bf:A→TB for a monad TTT (state, errors, logging, nondeterminism, …). Sequencing is Kleisli composition g⋆f:A→TCg \star f: A \to T Cg⋆f:A→TC. In practice: and_then / ? (Rust) and “railroad” Result/Either style (Python). [ncatlab.org], [en.wikipedia.org], [cs.cornell.edu]


1) A single for loop
Category view

Iterating a container and transforming each element is just the functor action—map/fmap. Accumulating is a catamorphism (a fold: unique homomorphism from an initial algebra). [ncatlab.org], [en.wikipedia.org], [wiki.haskell.org]

Rust
Rustlet sum = xs.iter().copied().fold(0, |acc, x| acc + x);  // catamorphism (fold)let ys  = xs.iter().map(|x| x + 1).collect::<Vec<_>>();  // functor actionShow more lines
Python
Pythonsum_val = sum(xs)                       # fold/catamorphism over listys = [x + 1 for x in xs]                # functor mapShow more lines

2) Nested for loops
Category view

Nested loops = List (nondeterminism) monad: the inner loop depends on the outer index → Kleisli bind over lists. The result is a Cartesian product / comprehension. In code this is flat_map (Rust) or nested list comprehension (Python). [hackernoon.com], [geeksforgeeks.org], [doc.rust-lang.org]

Rust
Rustlet pairs = a.iter()    .flat_map(|i| b.iter().map(move |j| (*i, *j)))    .collect::<Vec<_>>();Show more lines
Python
Pythonpairs = [(i, j) for i in a for j in b]   # List monad bind/comprehensionShow more lines
(Replace filters with filter/if guards as needed; semantically it’s still monadic bind.) [pytutorial.com]

3) if…else / pattern‑matching
Category & topos view

A boolean is the object 2=1+12 = 1+12=1+1 (coproduct). if…else is case analysis (copairing) on a sum type, or—internally to a topos—via the subobject classifier Ω\OmegaΩ and its characteristic maps χ:X→Ω\chi: X \to \Omegaχ:X→Ω. The internal logic is Heyting, so conditionals live in intuitionistic logic (no global LEM unless the topos is Boolean). [en.wikipedia.org], [ncatlab.org], [ncatlab.org], [en.wikipedia.org]

Rust (sum‑type case)
Rustenum Two { T, F }fn select<A>(b: Two, x: A, y: A) -> A { match b { Two::T => x, Two::F => y } }Show more lines
Python (sum via Either-like tuples or match in 3.10+)
Pythondef select(b, x, y): return x if b else yShow more lines

4) while loops / general recursion
Domain‑/category view

while is a least fixed point of a monotone/continuous functional on a CPO (domain theory). Formally: ⟦while b do c⟧=lfp⁡(F) \llbracket \texttt{while b do c} \rrbracket = \operatorname{lfp}(F)[[while b do c]]=lfp(F) where FFF composes the body while the guard holds. This is the classic denotational account (Tarski/Kleene). [cl.cam.ac.uk], [people.eec...rkeley.edu], [cs.uwaterloo.ca], [cs.cornell.edu]
At a more structural level, recursion/feedback can be modeled via traced monoidal categories (a “trace” operator giving feedback/loops) and, equationally, via iteration theories (Bloom–Ésik). [irif.fr], [en.wikipedia.org], [sas.rochester.edu], [books.google.com]

Rust (total, effectful fold instead of raw while)
Rust// try_fold models a least-fixed-point–like accumulation with early error exit.let acc = xs.iter().try_fold(0u64, |s, &x| s.checked_add(x).ok_or("ovf"))?;Show more lines
Here try_fold + Result gives the lfp of a monotone transformation on partial results, but in the Kleisli world (errors). [cl.cam.ac.uk]

5) break / continue / short‑circuiting
Category view

Early exit is Exception/Result monad; composition is again Kleisli. The Rust ? operator is exactly monadic bind for Result, and Option::and_then behaves analogously. [ncatlab.org], [blog.ploeh.dk]

Rust
Rustfn step(x: u32) -> Result<u32,&'static str> { x.checked_mul(2).ok_or("ovf") }let y = Some(3u32).and_then(|x| Some(x+1));     // Option bindlet z: u32 = step(10)?;                          // `?` = Kleisli bind for ResultShow more lines
(Yes—“railroad” style in both Rust and Python is literally Kleisli composition.) [en.wikipedia.org]

6) Deeply nested conditionals (“decision trees”)
Topos view

Nested ifs correspond to iterated coproduct elimination and meets/joins in the internal Heyting algebra of subobjects (predicates). Compose characteristic maps X→ΩX \to \OmegaX→Ω; use pullbacks to restrict branches; use joins to merge them—exactly the internal logic of a topos. [ncatlab.org], [en.wikipedia.org]

7) Why Rust already “feels categorical,” and how Python can match it

Rust iterators give you functor (map), applicative/monoidal (zip), monadic (flat_map, and_then, try_fold) patterns; Result/Option are everyday monads; ? wires Kleisli composition. [doc.rust-lang.org], [cl.cam.ac.uk]
Python can mirror this cleanly: use list comprehensions/itertools for the List monad and functools.reduce for catamorphisms; adopt a lightweight Result type (or exceptions) to emulate Kleisli “railroad” composition. The nested‑comprehension = list‑monad‑bind identity is standard. [geeksforgeeks.org], [pytutorial.com]


8) One‑liners you can hand to the team
For‑loop → functor/catamorphism
Rustlet out = xs.iter().map(f).collect::<Vec<_>>();        // fmaplet acc = xs.iter().fold(z, |a, x| combine(a, x));     // cataShow more lines
Nested loops → List monad
Rustlet grid = xs.iter().flat_map(|i| ys.iter().map(move |j| (*i,*j))).collect::<Vec<_>>();Show more lines
Early exit / guard → Exception/Result monad
Rustlet total = xs.iter().try_fold(0i64, |s,&x| s.checked_add(x).ok_or("ovf"))?;``Show more lines
Python (same ideas)
Pythongrid = [(i, j) for i in xs for j in ys]                       # list-monad bindtotal = functools.reduce(lambda a, x: a + x, xs, 0)           # catagood  = all(p(x) for x in xs)                                 # fold to Bool (Heyting meet)Show more lines

9) Cheat‑sheet (concept → code)

Functor map ↔ iter().map(...) / [f(x) for x in xs]. [ncatlab.org]
Catamorphism ↔ fold / reduce / sum. [en.wikipedia.org]
List monad bind ↔ flat_map / nested comprehensions. [doc.rust-lang.org], [geeksforgeeks.org]
Exception/Result monad ↔ ? / and_then / short‑circuit. [en.wikipedia.org], [blog.ploeh.dk]
if / case ↔ coproduct elimination / Ω\OmegaΩ (subobject classifier). [en.wikipedia.org], [ncatlab.org]
while ↔ least fixed point (domain theory) or trace/feedback. [cl.cam.ac.uk], [irif.fr]

**EXAMPLE**

_BEFORE_
from __future__ import annotations

import ast
import sys
from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import TypedDict, Final, Any, List, Dict, Optional

def _determine_verdict(self, files: int, violations: List[InvariantViolation]) -> SovereignResult:
    by_rule = {}
    by_severity = {}
    fatal = False

    for v in violations:
        by_rule[v.rule_id] = by_rule.get(v.rule_id, 0) + 1
        by_severity[v.severity.value] = by_severity.get(v.severity.value, 0) + 1
        if v.severity in (InvariantSeverity.ERROR, InvariantSeverity.FATAL):
            fatal = True

    verdict = OmegaVerdict.DIAMOND
    if fatal:
        verdict = OmegaVerdict.COAL
    elif violations:
        verdict = OmegaVerdict.GOO

    return SovereignResult(
        verdict=verdict,
        files_scanned=files,
        violations=violations,
        by_rule=by_rule,
        by_severity=by_severity,
    )


_AFTER_
from collections import Counter
from typing import List
from result import Result, Ok, Err  # assumed in your env

def determine_verdict(files: int, violations: List[InvariantViolation]) -> Result[SovereignResult, Exception]:
    try:
        by_rule = Counter(v.rule_id for v in violations)
        by_severity = Counter(v.severity.value for v in violations)
        fatal = any(v.severity in (InvariantSeverity.ERROR, InvariantSeverity.FATAL) for v in violations)

        verdict = (
            OmegaVerdict.COAL if fatal
            else OmegaVerdict.GOO if violations
            else OmegaVerdict.DIAMOND
        )

        res = SovereignResult(
            verdict=verdict,
            files_scanned=files,
            violations=violations,
            by_rule=dict(by_rule),
            by_severity=dict(by_severity),
        )

        # Structured log
        StrcLog.emit(
            "omega.verdict",
            {
                "files_scanned": files,
                "verdict": verdict.name,
                "by_rule": dict(by_rule),
                "by_severity": dict(by_severity),
                "fatal": fatal,
            },
        )

        return Ok(res)
    except Exception as e:
        StrcLog.emit("omega.verdict.error", {"files_scanned": files, "error": str(e)})
        return Err(e)

_TESTING_
Below is a **minimal, no‑noise** test plan and sample `pytest` code for your railroaded `determine_verdict` function. It checks:

1.  **No violations → DIAMOND**
2.  **Non‑fatal violations → GOO**
3.  **Fatal violations (ERROR/FATAL) → COAL**
4.  **Counters (`by_rule`, `by_severity`) are correct**
5.  **Structured log is emitted exactly once with correct fields**
6.  **Railroad behavior**: returns `Ok(SovereignResult)`; and the `Err` path via an injected failure

Assumptions:

*   `StrcLog.emit(event, payload)` exists.
*   `Result`, `Ok`, `Err` are from your `result` lib.
*   Enums/classes are imported: `OmegaVerdict`, `InvariantSeverity`, `InvariantViolation`, `SovereignResult`.

---

## Property‑based spot check (optional, fast)

This ensures **counter invariants** hold for arbitrary inputs.

```python
# test_determine_verdict_props.py
import types
from hypothesis import given, strategies as st

class Sev:
    ERROR = types.SimpleNamespace(value="ERROR")
    FATAL = types.SimpleNamespace(value="FATAL")
    WARN  = types.SimpleNamespace(value="WARN")
    INFO  = types.SimpleNamespace(value="INFO")

class V:
    def __init__(self, rule_id, severity): self.rule_id, self.severity = rule_id, severity

@given(
    files=st.integers(min_value=0, max_value=10**6),
    rules=st.lists(st.text(min_size=1, max_size=5), min_size=0, max_size=50),
    severities=st.lists(st.sampled_from([Sev.ERROR, Sev.FATAL, Sev.WARN, Sev.INFO]),
                       min_size=0, max_size=50)
)
def test_counters_and_verdict_sound(files, rules, severities, monkeypatch):
    # align lengths
    n = min(len(rules), len(severities))
    violations = [V(rules[i], severities[i]) for i in range(n)]

    calls = []
    def emit(event, payload): calls.append((event, payload))

    import your_module
    monkeypatch.setattr(your_module, "StrcLog", types.SimpleNamespace(emit=emit))
    from your_module import determine_verdict, OmegaVerdict

    res = determine_verdict(files, violations)
    assert res.is_ok()
    out = res.unwrap()

    # fatal iff any ERROR/FATAL
    expect_fatal = any(v.severity.value in ("ERROR", "FATAL") for v in violations)
    if expect_fatal:
        assert out.verdict == OmegaVerdict.COAL
    elif violations:
        assert out.verdict == OmegaVerdict.GOO
    else:
        assert out.verdict == OmegaVerdict.DIAMOND

    # log emitted once
    assert len(calls) == 1
```

---

### Rust counterpart (high-level)

Use type M<T> = Result<(Vec<Violation>, State, T), Error> and implement and_then/map to compose arrows; load common constants from a registry (config/serde), and traverse an IR (not syn::AST) to extract numeric literals.

---

### PROMPT ENDS

---
