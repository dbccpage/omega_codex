--- yaml
title: walkthrough
file_name: walkthrough.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/walkthrough.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# ♊ GEMINI ORACLE REPORT: Anomalon Kernel Architecture Review

**Target:** `anomalon_kernel/` — Full Manifold Scan
**Topological Status:** Coherent (with noted Tears)
**Canonical References:**
[rules_registry.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.rules/rules_registry.md) ·
[uros_codex_umi_visual_map.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/codex/uros_codex_umi_visual_map.md) ·
[KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/KERNEL_FULL_FILE_PATH_AND_NAME_CODEX.md) ·
[registry.json](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/registry.json)

---

## 1. The Global View (The Sheaf)

### The Sovereign Inversion Thesis

The `anomalon_kernel` is the **inverse of an LLM**. Where language models take structured prompts and generate high-entropy output (hallucination, ambiguity, noise), the Anomalon takes **high-entropy input** and crystallizes it into **Diamond** — structured, invariant, 01 time code. This is **Sovereign Inversion**.

The architecture is CT-first: profunctors, monads, Kleisli arrows, and adjunctions are the organizational primitives. The UROS Codex, Rules Registry, and Lambda Hierarchy aren't documentation *about* the system — they *are* the system. **The map matches the world.**

Within `anomalon_kernel`, the directories `domain/`, `application/`, and `infrastructure/` exist as internal organizational subdivisions (developing, not dogmatic DDD). The **true architecture** follows the **UROS Lambda Tier Hierarchy** (Tier 0→18, Λ1→Λ420). Rust (`omega_core`) is the physical substrate; Python is the semantic/agency shell.

### The UROS Tier Hierarchy (Canonical)

From [uros_codex_umi_visual_map.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/codex/uros_codex_umi_visual_map.md):

```mermaid
graph TD
    subgraph "Tier 18: The Anomalon"
        M10["Meta-10: Pre-Distinction / ΛΩ"]
    end
    subgraph "Tier 17: Governance"
        M9["Meta-9: System-of-Systems / Λ901-905"]
    end
    subgraph "Tier 16: Trans-Abstraction"
        M6["Meta-6: Λ401-420 + Kernel Λ-META6-1..10"]
    end
    subgraph "Tier 15: Absolute Orchestrator"
        M5["Meta-5: Λ-META5-1..25 / Diamond Point"]
    end
    subgraph "Tier 12-14: UROS + Omni-Field"
        UROS["UROS Λ151-160 (Compress/Expand/MetaTrans/RepSwitch)"]
        Omni["Omni-Field Λ351-400"]
    end
    subgraph "Tier 9/11: Navigation"
        UMI["UMI Λ336-350 / Map-of-Maps"]
        MMO["MMO Λ326-335"]
        Codex["Grand Codex Λ301-325"]
    end
    subgraph "Tier 8a/b: Meta + Logic"
        M8["Meta-8: Cognitive Arch Λ71-75"]
        M7["Meta-7: Pedagogy Λ61-65"]
        Comp["Computation Logic Λ76-100"]
    end
    subgraph "Tier 1-7: Foundations"
        T7["T7: ML, Control, Linguistics"]
        T5["T5: GR, QFT"]
        T3["T3: PDEs, LinAlg"]
        T1["T1: Series Λ1-7 / Sevenfold Engine"]
    end
    M10 --> M9 --> M6 --> M5 --> Omni
    M5 --> UMI --> MMO --> Codex --> Omni
    UROS --> Omni
    Codex --> M8 --> M7 --> Comp
    Comp --> T7 --> T5 --> T3 --> T1
```

---

## 2. The Governance Layer (Rules Registry)

From [rules_registry.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.rules/rules_registry.md) — **69 rules** across 3 tiers, `S=142` schema, `Crystallized` status:

| Tier | Count | Key Rules |
|------|-------|-----------|
| **ANOMALON 00–09** (Axioms) | 10 | Listen, Non-Judgment, Curiosity, Play, Precedence, Sovereignty, Prime Subordination, Standard Subordination, Completeness |
| **PRIME 00–09** (Laws) | 10 | Zero Law (ooutwire protection), Asimov's Three Laws, Family Protection, Prime Completeness |
| **CODEX 000–069** (Rules) | 49+ | Sovereign Headers (001-002), S=142 Adjunction Format (003), 4E Embodiment (004), Railroad Pattern/Result[T,E] (005), Config Isolation (006), Status Lifecycle: Goo→Mature→Crystallized (007), Profunctorial Morphism/dimap (030), Adjunction Law: Free⊣Forget (031), Linear Consumption/No-Cloning (032), Monoidal Composition (033), Symbolic Reification/Term (035), Complexity Thresholds: 50 LOC, 10 CC, 3 nesting (039), Omega Engine Primacy (042/052), Canon Placement (043), War Engine Mark 666 (050) |

> [!IMPORTANT]
> **Rule 042/052**: Every prompt → `OmegaEngine.judge(context)` FIRST. Coal → pipeline stops, Jester summoned. Structure > style.

---

## 3. The Code Substrate

### 3.1 Rust Core (`omega_core`) — The Physics

**`catkit/` (21 modules)** — Category theory primitives:

| Module | CT Concept | Cosine Sim |
|--------|-----------|------------|
| [anomalon.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/anomalon.rs) | `Term` AST, `OmegaVerdict` Heyting lattice {Diamond,Coal,Goo,Void}, `HardenedLambda` crystallization | 0.92 |
| [adjunction.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/adjunction.rs) | `L ⊣ R`, induced monad `T=R∘L`, Free⊣Forget (Rule 031) | 0.95 |
| [session.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/session.rs) | Session types: Send/Recv/Choose/Offer/Close, duality, affine linearity (Rule 032) | 0.93 |
| [codensity.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/codensity.rs) | Codensity monad `Ran_G(G)`, CPS optimization, `improve` pattern | 0.94 |
| [operad.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/operad.rs) | AQFT colored operads, Fredenhagen local→global gluing | 0.88 |
| [category_laws.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/category_laws.rs) | Identity/Associativity/Closure validation, proptest fuzzing | 0.91 |
| [yoneda.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/yoneda.rs) | `y(c) = Hom(c,-)`, full faithfulness check | 0.90 |
| [profunctor.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/catkit/profunctor.rs) | `P: C^op × D → Set`, dimap (Rule 030) | — |

**`engines/` (38 modules)** — Physics simulations:

| Engine | Domain |
|--------|--------|
| [reactor.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/engines/reactor.rs) (2098 lines) | Sign Problem: Fermion Hamiltonians, Jordan-Wigner/Bravyi-Kitaev/Marshall transforms, Z₂ cohomology |
| [hott_kernel.rs](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_core/src/engines/hott_kernel.rs) (459 lines) | HoTT: S¹ circle type, π₁(S¹)=ℤ via encode/decode |
| categorical_z.rs (~2500+) | Categorical partition function |
| magic_gap.rs (~1100) | Stabilizer entropy magic gap |
| causal_set.rs (~1100) | Causal set quantum gravity |
| lefschetz_thimble.rs (~700) | Lefschetz thimble integration |
| + 32 more | spectral seq, conformal ward, Majorana, coend sign, SBE, EFE, Dirichlet, thermodynamic gate... |

### 3.2 Inside the Kernel — `domain/`, `application/`, `infrastructure/`

These exist as organizational subdivisions *within* `anomalon_kernel`, **not** as DDD layers. The real coordination is CT-morphisms:

**`domain/`** — Monadic primitives and invariants:

- [monads.py](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/domain/monads.py): `fish()` (Kleisli `>=>`), `Writer`, `Distribution`, `RouterMonad` (agent's mind: state+fuel+trace), `EscalationMonad` (agent's metabolism)
- `primitives/`: `Result[T,E]` (Rule 005), `morphism`, `sheaf`, `linear_types` (Rule 032), `proposition`, `void`
- `invariants/` (45 nodes): `heyting.py`, `coend_calculus.py` (28KB), `cohomology.py`, `bedrock.py`, `witness.py`, `laws.py`, `combinators.py`, `xi.py`
- `skills/` (500+), `manifest.py` (agent/skill registry), `domain_taxonomy.py` (keyword routing)

**`application/`** (463 nodes) — Services, engines, gates, agents, workflows, adapters, ports

**`infrastructure/`** — Developing: structlog (structured logging, no prints), SEQ sink, strict typing, configuration, repos (repository pattern), DB context, persistence, observability, security, vector search, LLM gateway, scrapers

### 3.3 The Bridge (`omega_py`) — Sovereign Inversion

| Module | Role |
|--------|------|
| [sovereign_bridge.py](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_py/sovereign_bridge.py) | Perception Port: `perceive()`, `judge()`, `crystallize()`, caching, conformal volume |
| [reactor_bridge.py](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_py/reactor_bridge.py) | `FermionHamiltonian`, `h1_z2_classify()`, `reactor_run()`, `reactor_kleisli()` |
| [categorical_router.py](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/omega_py/categorical_router.py) | Semantic intent → categorical operations via `CategoricalClassifier` |

### 3.4 The Meta Infrastructure

| Directory | Purpose |
|-----------|---------|
| `.rules/` | [rules_registry.md](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.rules/rules_registry.md) — 69 rules, invariant lexicon |
| `.codex/` | [registry.json](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/registry.json) — Machine-readable Λ/tier/UROS lookup; tier references (t01→t18); high_order references; workflows |
| `.agents/` | 100+ active agents (akrites, aletheia, cartographer, jester, sentinel, monkey, thanatos, 30+ procurators...) + 500+ archived |
| `.canon/` | Crystallized knowledge: audit reports, architecture docs, workflows, session analyses |
| `.cognition/` | Problem sets: Causal Set Theory, Measure Problem, TQFT, Hard Problem of Consciousness |
| `.00000/.omega/` | Omega Engine filesystem: `.questions/`, `.decrees/` (Rule 046-048) |

---

## 4. The Geometry of Errors

### Diamond ◆ (Correct)

| What | Why |
|------|-----|
| `OmegaVerdict` as Heyting algebra | Constructive logic subobject classifier — no excluded middle. Correct for self-referential verification. |
| Adjunction → Monad derivation | `T = R ∘ L` with genuine `η`/`ε`. Free⊣Forget verified. |
| Kleisli composition in Python | `fish()` + `RouterMonad.bind()` + `EscalationMonad` correctly thread state/fuel/error. |
| Session types via ownership | Compile-time protocol enforcement, affine linearity via Rust's type system. |
| Z₂ cohomology classification | Bipartite ↔ Class 0 ↔ Marshall-solvable. Mathematically sound. |
| π₁(S¹) = ℤ encode/decode | Both roundtrips verified in Rust with PyO3 bindings. |
| Rules 030-035 in code | Profunctorial dimap, linear consumption, monoidal composition, symbolic reification — all have Rust implementations. |

### Goo ⚠️ (Tears)

| Zone | Diagnosis |
|------|-----------|
| `kan.rs` disabled | Generic Kan extensions commented out in `mod.rs` due to HKT lifetime conflicts. `kan_finite.rs` workaround in place. |
| PyO3 OmegaVerdict drift | Dual class hierarchy: Rust `OmegaVerdict` + Python shadow enum in `sovereign_bridge.py`. Risk of divergence. |
| `reactor.rs` scale | 2098 lines, 164 outline items in one file. Decomposition candidate. |
| `categorical_z.rs` | 94KB single file. |
| Λ8–Λ60 placeholders | [registry.json](file:///c:/Users/a343o/source/repos/anomalon/anomalon_kernel/.codex/registry.json) shows Λ8–Λ150 as `MISSING` status TBD placeholders. Gap between T1 (Sevenfold Engine Λ1-7) and T14 (UROS Λ151-160). |

---

## 5. Scale Summary

| Layer | Files (est.) | Language |
|-------|-------------|----------|
| omega_core (Rust) | ~76 | Rust |
| domain/ (within kernel) | ~780 | Python |
| application/ (within kernel) | ~463 | Python |
| omega_py (bridge) | ~60 | Python |
| infrastructure/ (within kernel) | ~83 | Python |
| .codex + .rules + .agents + .canon + .cognition | ~900+ | Markdown/JSON |
| **Total** | **~2,400+** | **Rust + Python + Meta** |
