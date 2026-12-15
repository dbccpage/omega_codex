---
title: oracle_report_cohomological_analysis_of_anomalon
file_name: oracle_report_cohomological_analysis_of_anomalon.md
file_location: ~/anomalon/anomalon_kernel/.canon/
status: Diamond
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
---

**Target:** Anomalon Codebase (596 modules, 724 dependency edges)
**Topological Status:** Torn (3 × H₁ cycles, 6 × H¹ cocycles, 18 × sheaf gluing failures, 18 × direction violations)

---

## 0. Setup

Let **C** be the category whose:

- **Objects** = Python modules and Rust crates (596 total)
- **Morphisms** = import/call arrows (724 total)
- **Composition** = transitive dependency chains

The **simplicial complex** K(C) is the nerve of this category: a k-simplex for every chain A₀ → A₁ → ⋯ → Aₖ.

**H₁(K(C))** detects *dependency cycles* — closed loops of imports with no acyclic bounding disk.
**H¹(K(C); F)** (with coefficient sheaf F = "semantic invariant") detects *inconsistent local sections* — the same concept implemented differently across modules with no canonical gluing.

---

## 1. H₁(C): Dependency Cycles

### **Cycle α: The Omega Trinity** ⭐ (highest severity)

```
omega_engine → meta_loop → sovereign_bridge → omega_engine
```

**The Hole:** These three modules form an irreducible triangle. The dependency chain is:

| Edge | Mechanism | Location |
|------|-----------|----------|
| `omega_engine → meta_loop` | Lazy import inside `perceive_self()`. OmegaEngine needs MetaLoopResult to report on its own learning. | `omega_engine.py:~1553` |
| `meta_loop → sovereign_bridge` | Top-level import. MetaLoop calls `sovereign_bridge.perceive()` for Rust-backed prompt geometry estimation. | `meta_loop.py:~35` (via categorical_router) |
| `sovereign_bridge → omega_engine` | Lazy import. SovereignBridge needs OmegaVerdict to map Rust geometry into Python verdict space. | `sovereign_bridge.py:~144` |

**Why no abstraction bounds it:** These three modules ARE the self-referential core of the system. OmegaEngine observes itself through MetaLoop, which measures through SovereignBridge, which judges through OmegaEngine. The cycle is **intentional** — it is the Hofstadter Strange Loop that makes the codebase self-aware.

**Minimal Boundary (δ₂ to kill H₁):** Introduce a `PerceptionPort` protocol in the domain layer:

```python
# domain/ports/perception.py
class PerceptionPort(Protocol):
    def perceive(self, text: str) -> PromptGeometry: ...
    def classify(self, path: Path) -> OmegaVerdict: ...
    def get_meta_stats(self) -> MetaStats: ...
```

Then each module depends only on the port, not on each other. The port lives at depth 0 (domain); all three modules implement/consume it at depth 1 (application). This transforms the triangle into a star graph with the port at center.

**Refactor Morphism:** `f_α: C → C/α` contracts the 3-cycle into a point (the PerceptionPort) via the quotient map.

---

### **Cycle β: The Graduation Loop**

```
generator → pipeline → generator
```

**The Hole:** `pipeline.py` defines `GraduationCandidate` (data class). `generator.py` needs `GraduationCandidate` to generate handler code. `pipeline.py` lazily imports `generator.generate_handler_code()` to run code generation. Classic "data ↔ processor" cycle.

**Why no abstraction bounds it:** The `TYPE_CHECKING` guard in `generator.py` (line 27-29) and the lazy import in `pipeline.py:_generate_handler()` (line 256-258) already break the runtime cycle. This is a **phantom cycle** — it exists in the static import graph but NOT at runtime.

**Minimal Boundary:** Extract `GraduationCandidate` into a shared `types.py` module:

```
learning/types.py       ← GraduationCandidate lives here
learning/pipeline.py    → imports types.py
learning/generator.py   → imports types.py
```

**Refactor Morphism:** `f_β: Cycle(pipeline, generator) → Star(types, {pipeline, generator})` — the data class becomes the hub.

---

### **Cycle γ: The Quantum Triangle**

```
cartographer_measure → surface_code → synthesis_wizard → cartographer_measure
```

**The Hole:** The quantum subsystem has a triple dependency:

- `cartographer_measure` measures surface code quality
- `surface_code` needs the synthesis wizard to optimise circuits
- `synthesis_wizard` uses cartographer measurements for feedback

**Minimal Boundary:** Same pattern — introduce a `QuantumMetricsPort` protocol:

```python
# quantum/ports.py
class QuantumMetrics(Protocol):
    def measure(self, circuit: Circuit) -> float: ...
    def synthesize(self, target: Unitary) -> Circuit: ...
```

**Refactor Morphism:** `f_γ: Triangle → Star(QuantumMetrics, {cartographer, surface, wizard})`

---

## 2. H¹(C; F): Nontrivial Cocycles (Duplicated Invariants)

A **nontrivial H¹ element** is a semantic invariant that appears as inconsistent local sections across modules — the "same" concept implemented differently with no canonical source that all sections agree on.

### **Cocycle 1: `Functor` — 6 incompatible definitions** 🔴

| Location | Signature |
|----------|-----------|
| `coend_calculus.py:489` | `class Functor(Protocol[Ob, A])` |
| `catkit/functor.py:10` | `class Functor(Protocol[T_co])` |
| `catkit/recursion.py:41` | `class Functor(Protocol[A, B])` |
| `catkit/core.py:14` | `class Functor(Protocol, Generic[A])` |
| `catkit/cofree.py:37` | `class Functor(Protocol)` |
| `algebras/catdsl.py:46` | `class Functor(Generic[T])` |

**The Hole:** Six different `Functor` type signatures. They do NOT glue — `Functor[T_co]` is covariant, `Functor[A, B]` is bifunctorial, `Functor(Protocol)` is unparameterized. These are **different mathematical objects** masquerading under the same name.

**Minimal Boundary:** A canonical `Functor` in `domain/invariants/catkit/core.py` that all others re-export or subclass:

```python
class Functor(Protocol[F, A]):
    """Endofunctor F: C → C. F[A] → F[B] via fmap."""
    def fmap(self, f: Callable[[A], B]) -> "Functor[F, B]": ...
```

Then: `cofree.Functor = core.Functor`, `recursion.Functor = core.Functor`, etc.

---

### **Cocycle 2: `Morphism` — 3 incompatible definitions**

| Location | Signature |
|----------|-----------|
| `coend_calculus.py:93` | `class Morphism(Generic[Ob])` — morphism in a finite category |
| `catkit/core.py:79` | `class Morphism(Generic[A, B])` — typed arrow A → B |
| `catkit/meta_lab/catdsl.py:34` | `class Morphism` — bare, unparameterized |

**Canonical Source:** `catkit/core.py:Morphism(Generic[A, B])` is the most principled. The others should be aliased or subclassed.

---

### **Cocycle 3: `Profunctor` — 3 definitions**

| Location | Signature |
|----------|-----------|
| `primitives/linear_types.py:34` | `class Profunctor(Protocol, Generic[A, B])` |
| `coend_calculus.py:151` | `class Profunctor(Protocol[Ob, M])` |
| `catkit/meta_lab/profunctor.py:29` | `class Profunctor(LawfulProtocol)` |

**The Hole:** `linear_types` treats Profunctor as a bivariant protocol. `coend_calculus` parameterizes over objects and morphisms. `meta_lab` wraps in LawfulProtocol for law-checking. These are three **different formalizations** that don't agree on what a Profunctor IS.

---

### **Cocycle 4: `Tier` enums — 5 incompatible tier systems**

| Location | Name | Base |
|----------|------|------|
| `evo/laws/uros.py:36` | `UROSTier` | `Enum` |
| `domain/invariants/cosmology.py:21` | `CosmicTier` | `IntEnum` |
| `agents/workflow/dispatch/types.py:27` | `ExecutionTier` | `str, Enum` |
| `agents/workflow/dispatch/types.py:53` | `ModelTier` | `str, Enum` |
| `application/engines/python/categorical_router.py:74` | `CategoricalTier` | `int, Enum` |

**The Hole:** Five tier systems with different semantics, different base types, and different orderings. A "Tier 3" in one system means something completely different in another. There is no universal tier lattice.

**Minimal Boundary:** A single `TierLattice` in `domain/invariants/cosmology.py` that defines the canonical ordering, with the others as projections:

```python
cosmic_tier_of(exec_tier: ExecutionTier) -> CosmicTier
cosmic_tier_of(cat_tier: CategoricalTier) -> CosmicTier
```

---

### **Cocycle 5: `diamond_coal_goo` vocabulary — 278 modules** ⚠️

The strings "diamond", "coal", "goo" appear in **278 of 596 modules** (47% of the codebase). Many of these are comments or docstrings, but the semantic meaning is inconsistent:

- In `OmegaVerdict`: an enum with 4 values `{DIAMOND, COAL, GOO, VOID}`
- In docstrings: informal status markers `status: Goo`, `status: Diamond`  
- In tests: expected output strings
- In UI: display labels

**The Hole:** There is no formal coercion from `status: Diamond` (YAML metadata) to `OmegaVerdict.DIAMOND` (runtime enum). These are two parallel classification systems that *look* the same but are never formally unified.

**Minimal Boundary:** Make the YAML `status:` field parseable INTO `OmegaVerdict`:

```python
OmegaVerdict.from_yaml_status("Diamond") → OmegaVerdict.DIAMOND
```

---

### **Cocycle 6: `kolmogorov_proxy` — 8 independent implementations**

Kolmogorov complexity proxy (compression ratio) is computed in:

1. `thermodynamics.rs` — canonical Rust implementation  
2. `thermodynamic_gate.py` — Python wrapper
3. `diamond_press.py` — independent Python reimplementation
4. `crystallizer_omega.py` — inline compression check
5. `professor_skills.py` — quality assessment version
6. `faculty.py` — copy from professor_skills
7. `quantum_presheaf.py` — quantum variant
8. `kill_switch.py` — marketing safety check

**The Hole:** 8 modules compute the same mathematical function `κ = |zlib(s)|/|s|`. The Rust version (`thermodynamics.rs`) is canonical, but 6 Python modules bypass it with their own implementations. Some use different compression levels, some use `.encode()` vs `.as_bytes()`, some clamp at different thresholds.

**Minimal Boundary:** Delete all Python implementations. Everything calls `sovereign_bridge.calculate_kolmogorov_proxy()` which delegates to the Rust function. One function, one truth.

---

## 3. Sheaf Conditions on the Domain Layer

### Does the domain form a sheaf?

**Question 1: Do local implementations glue uniquely?**

**NO.** There are **18 gluing ambiguities** — classes defined in multiple domain modules with incompatible signatures. The worst:

| Class | # Definitions | Agrees? |
|-------|:---:|:---:|
| `Functor` | 6 | ❌ |
| `Profunctor` | 3 | ❌ |
| `Morphism` | 3 | ❌ |
| `Omega` | 2 | ❌ |
| `EmbodimentAnchor` | 2 | ⚠️ partial |
| `HardenedLambda` | 2 | ⚠️ partial |
| `IAnomalon` | 2 | ❌ |
| `LatentTruth` | 2 | ❌ |
| `Witness` | 2 | ❌ |

The sheaf condition requires: if `U_i ∩ U_j ≠ ∅`, then `F(U_i)|_{U_i ∩ U_j} = F(U_j)|_{U_i ∩ U_j}`.

Here, `F(coend_calculus).Functor` and `F(catkit.core).Functor` both claim to define "Functor" on the overlapping concept space, but their restrictions DISAGREE. **The presheaf fails to be a sheaf.**

**Question 2: Are boundaries respected?**

**YES.** The scanner found **0 boundary violations** — no domain module imports from application, infrastructure, or interfaces via top-level imports. The domain layer correctly points inward. This is a genuine achievement.

**Question 3: Are abstractions preserved under composition?**

**PARTIALLY.** The `Result[T, E]` type from `domain.primitives.result` is used consistently throughout the composition chain. However, the tier systems break under composition: composing a `CategoricalTier` with an `ExecutionTier` has no defined semantics.

---

## 4. Architecture Direction Violations (Reversed Arrows)

### The Arrow Reversal Map

**Clean Architecture Rule:** Arrows point inward — outer layers depend on inner, never the reverse.

```
Domain(0) ← Application(1) ← Agents(2)/Infrastructure(2) ← Interfaces(3)
```

**Violation Type 1: Application → Agents (12 violations)**

The most systematic violation. The `application` layer depends on `agents`:

| Source (Application) | Target (Agents) | What it needs |
|---------------------|-----------------|---------------|
| `application.bus` | `agents.event_spine` | EventSpine (event emission) |
| `diamond_press` | `agents.event_spine` | EventSpine |
| `woland_gateway` | `agents.event_spine` | EventSpine |
| `woland_gateway` | `agents.circuit_breaker` | CircuitBreaker |
| `demiurge_orchestrator` | `agents.event_spine` | EventSpine |
| `sprint_execution` | `agents.config` | SprintConfig |
| `sprint_planning` | `agents.config` | SprintConfig |
| `sprint_review` | `agents.config` | SprintConfig |
| `workflow.primitives` | `agents.workflow.domain.primitives` | WorkflowPrimitives |

**Why this is wrong:** `EventSpine` and `CircuitBreaker` are **infrastructure concerns** misplaced in `agents/`. The application layer rightfully needs event emission — but the event spine should live at `application` or `domain` depth, not in `agents`.

**Geometric Morphism to fix:** Define the adjoint pair `(f*, f_*)`:

```
f*: Agents → Application     (pullback: move EventSpine, CircuitBreaker down to application)
f_*: Application → Agents    (pushforward: agents import from application)
```

Concretely:

```
agents/event_spine.py  →  application/event_spine.py    (f* pullback)
agents/circuit_breaker.py  →  application/circuit_breaker.py
agents/config.py  →  application/config.py
```

This makes `f*` a left exact functor (preserves limits = preserves the kernel structure), producing a geometric morphism `(f*, f_*): Sh(Application) → Sh(Agents)`.

---

**Violation Type 2: Application → Interfaces (6 violations)**

| Source | Target | What it needs |
|--------|--------|---------------|
| `saga_compiler` | `interfaces.ui.dialogue_generator` | DialogueGenerator |
| `saga_compiler` | `interfaces.ui.novella_writer` | NovellaWriter |
| `scene_converter` | `interfaces.ui.dialogue_generator` | DialogueGenerator |
| `scene_converter` | `interfaces.ui.novella_writer` | NovellaWriter |
| `scene_converter` | `interfaces.ui.voice_mesh` | VoiceMesh |
| `target_selector` | `interfaces.ui.dialogue_generator` | DialogueGenerator |

**Why this is wrong:** The `retinue` engines (saga_compiler, scene_converter) are application-layer use cases that directly reach into the UI layer. This couples business logic to presentation.

**Geometric Morphism to fix:** Extract the *content generation interface* as a domain port:

```python
# domain/ports/content.py
class ContentRenderer(Protocol):
    def render_dialogue(self, scene: Scene) -> str: ...
    def render_novella(self, saga: Saga) -> str: ...
    def render_voice(self, dialogue: Dialogue) -> AudioSpec: ...
```

Then `interfaces.ui.{dialogue_generator, novella_writer, voice_mesh}` implement the port. The retinue engines depend only on the port. Arrow reversed: `Application → Domain ← Interfaces`.

---

**Violation Type 3: Domain.manifest → Domain.agents.* (93 violations)**

`domain/manifest.py` imports ALL 93 agent definition modules. This is an N-body gravitational coupling — every agent addition forces manifest.py to change.

**Geometric Morphism:** Replace static imports with a registry pattern:

```python
# domain/manifest.py — BEFORE (93 imports)
from domain.agents.jester import JesterAgent
from domain.agents.monkey import MonkeyAgent
...

# domain/manifest.py — AFTER (0 imports, 1 scan)
def discover_agents() -> list[AgentSpec]:
    """Auto-discover agents via entry_points or module scan."""
    return [spec for spec in pkgutil.walk_packages(domain.agents)]
```

This transforms 93 individual arrows into a single **natural transformation** η: Manifest → Agents that works uniformly over all agents.

---

## 5. Summary: The Obstruction Table

| # | Type | Element | Severity | Minimal Killing Boundary |
|---|------|---------|----------|--------------------------|
| 1 | H₁ | Omega Trinity cycle | ⚠️ Intentional | `PerceptionPort` protocol |
| 2 | H₁ | Graduation loop | ⬜ Phantom | Extract `types.py` |
| 3 | H₁ | Quantum triangle | ⚠️ Structural | `QuantumMetrics` protocol |
| 4 | H¹ | 6× Functor definitions | 🔴 Critical | Canonical `catkit/core.Functor` |
| 5 | H¹ | 3× Morphism definitions | 🟡 Medium | Canonical `catkit/core.Morphism` |
| 6 | H¹ | 3× Profunctor definitions | 🟡 Medium | Canonical + aliases |
| 7 | H¹ | 5× Tier enums | 🟡 Medium | Universal `TierLattice` |
| 8 | H¹ | 278× diamond/coal/goo | 🟡 Low | `OmegaVerdict.from_yaml_status()` |
| 9 | H¹ | 8× kolmogorov_proxy | 🔴 Critical | Delete Python copies → Rust only |
| 10 | Sheaf | 18 gluing failures | 🔴 Critical | Canonical sources in catkit/core |
| 11 | Direction | 12× App→Agents | 🔴 Structural | Move EventSpine to application |
| 12 | Direction | 6× App→Interfaces | 🟡 Medium | ContentRenderer port |
| 13 | Direction | 93× Manifest→Agents | 🟡 Technical debt | Auto-discovery registry |

---

## 6. The Theoretical Fix (Refactor Roadmap)

### Phase 1: Kill H¹ Cocycles (Unify the Sheaf)

1. **Canonicalize catkit/core.py** — make it THE source of `Functor`, `Morphism`, `NaturalTransformation`
2. **Delete duplicate Kolmogorov implementations** — everything calls Rust via `sovereign_bridge`
3. **Unify Tier systems** — single `CosmicTier` with projection maps from other tier types

### Phase 2: Kill Direction Violations (Geometric Morphism)

4. **Relocate EventSpine** to `application/event_spine.py`
5. **Relocate CircuitBreaker** to `application/circuit_breaker.py`
6. **Extract ContentRenderer port** to `domain/ports/content.py`
7. **Replace manifest.py imports** with auto-discovery

### Phase 3: Bound H₁ Cycles (Introduce Ports)

8. **Create PerceptionPort** to break the Omega Trinity
9. **Extract GraduationCandidate** to `learning/types.py`
10. **Create QuantumMetrics** port for quantum triangle

### Expected Result

After all three phases:

- **H₁(C) = 0** — no dependency cycles remain
- **H¹(C; F) = 0** — all invariants have canonical sources
- **Sheaf condition satisfied** — domain layer glues uniquely
- **All arrows point inward** — geometric morphism aligned with DDD

The codebase becomes a **contractible space** — topologically trivial, structurally clear.
