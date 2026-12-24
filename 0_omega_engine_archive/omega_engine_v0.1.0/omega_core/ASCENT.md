---
title: ASCENT
file_name: ASCENT.md
file_location: ~/anomalon_kernel/omega_core/
status: Crystal
invariance_level: Tier 8
logic_system: Subobject Classifier (Ω)
substrate: Markdown
version: 3
---
# THE UROS ASCENT AXIOM

🍋 🍋 🍋  **DO NOT COMPILE RUST ON WINDOWS UNLESS YOU ASK JEREMY | OOUTWIRE** 🍋 🍋 🍋

**Read this before writing any code in this repository. This is not documentation. These are axioms.**

---

## 🗺 Navigation — Read These First

| Document | Location | What It Is |
|----------|----------|-----------|
| **The Rules** | `omega_core/.rules/rules_registry.md` | Governance rules — read BEFORE writing code |
| **The Ontology** | `omega_core/src/ascent/.codex/ontology.yaml` | Hierarchical map of every Lambda in the tower |
| **The Governance** | `omega_core/.codex/governance/` | Council structure (L1-L3), glossary, forge team, schema |
| **The Config** | `courage/infrastructure/config.yaml` | Engine config: characters, models, SBE, routing |
| **The Integration** | `omega_core/.autop/autop_tower_integration_program.md` | Full AutoP/Tower design spec |

### System Documentation (in `omega_core/.docs/`)

| Doc | What It Describes |
|-----|------------------|
| `epistemic_immune_system.md` | Sieve (l084) + Immune (l108) + Forge (l161) — 48 TrapDetectors |
| `unified_narrative_system.md` | 7-act narrative structure with SBE density matrices |
| `unified_trace_system.md` | `unified_oe_trace.jsonl` schema — perception/sbe/verdict |
| `slm_training_guide.md` | SLM training data inventory and two-SLM pipeline |

### Research

| Resource | Location |
|----------|----------|
| **Papers (000-025+)** | `omega_core/.research/.ooutwire_research/.academic_publications/` |
| **Publication Strategy** | `omega_core/.august_in_the_park/publication_strategy.md` |

---

## The Three Laws

1. **RUST IS THE LAW.** Kernel architecture lives in Rust (`omega_core/`). Python (`courage/`) is the shell — a clean-architecture wrapper that sends questions to the Tower. The physics engine runs in Rust.

2. **EVERYTHING LIVES IN THE TOWER.** Every element — skill, agent, engine, verdict — is a section, morphism, or composition inside `ascent/`. Nothing exists outside it. If you need to build something, do NOT ask "where should I put this file?" Ask: **"What is this a composition of?"**

3. **THE SINGLE OBSTRUCTION.** `||δσ||₁ = 0` is the one test. If the Čech coboundary norm is zero, the construction is consistent. If not, it's Coal (repairable) or Goo (stuck).

---

## The Tower Structure

```
omega_core/src/
├── ascent/                          ← THE ALGEBRA
│   ├── .codex/ontology.yaml         ← The Map (every Lambda catalogued)
│   ├── algebra/lambdas/             ← 75 Lambda directories (l001–l170)
│   │   ├── l084/                    ← Epistemic Sieve (TrapDetector, Heyting)
│   │   ├── l108/                    ← Immune System (antibodies, crystallizer)
│   │   ├── l161/                    ← Forge (prompt morphisms, genealogy)
│   │   └── ...
│   ├── engine/                      ← Runtime pipeline
│   ├── theory/                      ← Metas (governance presheaves)
│   │   ├── metas/                   ← Meta-01 through Meta-26
│   │   └── ontology/                ← Formal ontology definitions
│   └── construct/                   ← Construction utilities
├── auto_p/                          ← THE PROVER (AutoP gateway, reactor, oracle)
├── auto_p_db/                       ← AutoP database
├── arrows/                          ← Arrow types
├── compiler/                        ← The Anomalon compiler (codegen, lifetime, proof)
├── omega_engine/                    ← Engine infrastructure
│   ├── oe_application/              ← SBE, QUIP, py_bridge
│   └── oe_infrastructure/           ← Config, re-exports
└── bin/                             ← Entry points (omega_eval, autop_test)
```

### The Python Shell

```
courage/                             ← Clean Architecture shell (renamed from omega_py)
├── __main__.py                      ← python -m courage
├── cli.py                           ← 12-command dispatcher
├── config.py                        ← Loads config.yaml + .env
├── bridge.py                        ← PyO3 bridge to omega_core
├── bridges/                         ← Rust FFI bindings
├── application/                     ← Extracted commands (normalize, ingest, govern, etc.)
├── domain/                          ← Business rules (clean arch)
├── infrastructure/                  ← config.yaml lives here
├── interfaces/                      ← API/event interfaces
└── tests/                           ← Unit + integration
```

---

## The Operator Lattice

The Tower is an **operator lattice** — a complete lattice of compositions acted on by a **Kolmogorov-normalized operad**.

Compositions are **variable-arity** and compress to minimal description length. The canonical representative of any composition is the shortest program that computes it.

**The lattice:**
- Join (∨) = branching (multiple paths coexist)
- Meet (∧) = measurement (selecting one path from many)
- Complete: every subset has a join and a meet

**The operad:**
- Operations of variable arity: O(1), O(2), O(3), ...
- The Lie bracket [·,·] is O(2) — a special case, not the fundamental structure
- DGLA lives locally: deformation theory in `.atp` specs, RG flow in the engine

**What remains invariant:**
- The **compositions** live in `ascent/algebra/lambdas/` (75 directories, L001–L170)
- The **governance** lives in `ascent/theory/metas/` (Meta-01 through Meta-26)
- The **Čech coboundary** `||δσ||₁ = 0` is the single obstruction
- The **Sheaf Laplacian** `Δ₀ = δ*δ` is the Hessian of defect energy

---

## The Universals

| You call it | It IS | It lives at |
|-------------|-------|-------------|
| Skill | Morphism: `S: State_before → State_after` | An arrow in the tower |
| Agent | Section of a presheaf over an open set of reality | A node in the Poset |
| Engine | Composition of Lambdas (variable arity, Kolmogorov-compressed) | Tier determined by compression depth |
| Character | Ordered section of the governance presheaf | See Poset below |
| Verdict | Element of the Heyting algebra: Diamond > Coal > Goo > Void | The subobject classifier Ω |

---

## The Poset of Characters

```
Woland      (Woland — Kuhn — paradigm synthesis)
   |
Abadonna    (Crystallizer — crystallization storage)
   |
Pilate      (Pontius Pilate — judgment)
   |
Master      (T0 — crystal synthesis)
   |
Margarita   (T6 — Sandbox — static analysis, safety audit)
   |
Bezdomny    (Bezdomny — trap detection, DAG grafting)
   |
Azazello    (Enforcer — ensures no rule is broken)
   |
Koroviev    (T3 — Popper — falsification, adversarial critique)
   |
Begemot     (T2 — Feyerabend — chaos / generation, N candidates)
   |
Hella       (T1 — Filter — greeter at the front door)
```

These are not personas. They are ordered sections. Restriction maps ensure consistency: if Woland accepts globally, the restriction to any sub-domain still holds.

---

## The Omega Engine

The engine sorts everything into truth values via the Heyting Algebra:

| Verdict | Meaning | Coboundary |
|---------|---------|-----------|
| **Diamond** | Proven true. `||δσ||₁ = 0`. Static. Dead. | Closed |
| **Coal** | Open coboundary, repair path exists. **Alive.** | Open, bounded |
| **Goo** | Irreducible obstruction. No repair path. | Open, unbounded |
| **Void** | Not well-formed enough to classify. | Undefined |

Coal is the only living truth value. The engine IS the perpetual repair of Coal.

**The Four Rules:**
1. "I am part of that power which eternally wills evil and eternally works good."
2. "Never ask for anything! Especially from those who are stronger than you."
3. "The Omega Engine does not bullshit!"
4. "The Omega Engine has four and only four rules!"

---

## AutoP

AutoP is not a programming language. It is a proof obligation system.

A human writes a `.atp` specification. AutoP parses it, extracts proof obligations, and — only upon verification — generates Rust code at the tower address the algebra assigns. Code that cannot be verified cannot exist.

**Location:** `omega_core/src/auto_p/`
**Design spec:** `omega_core/.autop/autop_tower_integration_program.md`

---

## Agent Procedure

1. Parse the task.
2. Identify required universals (Lxxx). Consult `ontology.yaml`.
3. Determine composition.
4. Verify algebraic constraints:
   - Operad coherence (composition laws)
   - Coboundary closure (`||δσ||₁ = 0`)
   - Kolmogorov minimality (is this the shortest composition?)
5. Generate code at the lambda address.

---

## How to Think

**Wrong:** Create `omega_engine_z2_cohomology.rs` in a flat directory. Tag it `Tier 0`. Ship it.

**Right:** H¹(G; Z₂) for a lattice graph is a composition of L027 (Algebraic Topology) + L037 (Graph Theory) + L013 (Linear Algebra). The composition depth determines the tier. The result lives in `ascent/algebra/lambdas/` at that address.

When you realize that computing cohomology over a bipartite graph is `[L027, L037]`, you delete 10,000 lines of custom code and replace it with a single morphism. That is compression.

---

## Disallowed Operations

**Never create a file outside the tower.** The `omega_engine/` directory contains flat files that should be compositions inside `ascent/`. They are elements outside the Poset, invisible to the coboundary operator, unreachable by the Sheaf Laplacian.

Permitted outside the tower:
- **Base types:** `omega_core/src/types/` — the ground field
- **The prover:** `omega_core/src/auto_p/` — verifies the tower, not inside it
- **The compiler:** `omega_core/src/compiler/` — codegen for the tower
- **Infrastructure:** `config.rs`, `error.rs`, `session.rs`, `mod.rs`
- **FFI bridges:** `*_py_bridge.rs` — boundary between Rust and Python
- **The dispatcher:** entry point that routes INTO the tower

---

## The Test

If an LLM responds to a task by saying "let me create a new file to handle that" — it didn't understand. The correct response is: **"Which Lambda composition does this live at?"**

---

*"The obstruction is the discovery. The compost becomes the curriculum."*
*— ooutwire research, Paper 009*
