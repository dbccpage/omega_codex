---
title: Epistemic Immune System
status: Reference
location: l084 (Sieve) + l108 (Immune) + l161 (Forge)
---

# Omega Engine — Epistemic Immune System

> Not quantum density matrix. Epistemic filtering with topological invariants.

---

## Architecture DAG

```
                     ┌───────────────────────────┐
                     │    EpistemicSieve (l084)   │
                     │  epistemic_sieve.rs        │
                     │  internal_logic.rs         │
                     │                            │
                     │  Heyting trichotomy:        │
                     │  Diamond / Coal / Paradox  │
                     │                            │
                     │  TrapDetector (48 types):   │
                     │  • SignErasure              │
                     │  • QuantumInterferenceErase │
                     │  • FrankfurtianBullshit     │
                     │  • PeanoSuccessorAbuse      │
                     │  • etc.                     │
                     └─────────────┬───────────────┘
                                   │
                    ┌──────────────┼──────────────┐
                    ▼              ▼              ▼
          ┌─────────────┐ ┌────────────┐ ┌────────────────┐
          │  immune.rs  │ │bezdomny.rs │ │epistemic_immune│
          │             │ │            │ │     .rs        │
          │AntiMorphism │ │TrapDetector│ │AntibioticMemory│
          │  structs    │ │  runtime   │ │  Aho-Corasick  │
          │EscapeStrat. │ │  checks    │ │  pattern match │
          └──────┬──────┘ └─────┬──────┘ └───────┬────────┘
                 │              │                │
          ┌──────▼──────────────▼────────────────▼───────┐
          │        hamiltonian_antibody.rs                │
          │   Logistic kinetics: kill-rate curves         │
          │   Antibody concentration dynamics over time   │
          └──────────────────────┬────────────────────────┘
                                 │
                  ┌──────────────┼──────────────┐
                  ▼              ▼              ▼
         ┌────────────┐ ┌────────────┐ ┌────────────────┐
         │antibody.rs │ │antibody_   │ │obstruction_    │
         │  single    │ │ system.rs  │ │   map.rs       │
         │  antibody  │ │  registry  │ │ H¹/H² mapping │
         └──────┬─────┘ └─────┬──────┘ └───────┬────────┘
                │             │                │
                └─────────────┼────────────────┘
                              ▼
              ┌───────────────────────────────────┐
              │        crystallizer.rs            │
              │  → pontius_pilate_crystallizations│
              │           .jsonl                  │
              │                                   │
              │  diamond_audit.rs (pass/fail)     │
              │  self_audit_presheaf.rs           │
              │  pontius_pilate.rs (judgment)     │
              └───────────────┬───────────────────┘
                              │
                              ▼
              ┌───────────────────────────────────┐
              │           Forge (l161)            │
              │  forge.rs → prompt_morphism.rs    │
              │  → genealogy.rs → agent_functor   │
              └───────────────────────────────────┘
```

---

## Core Mechanisms

### 1. Epistemic Sieve (l084)

Entry point. Every morphism passes through the sieve before reaching the immune system.

- **Heyting trichotomy:** `Diamond` (proven true), `Coal` (proven false), `SovereignParadox` (undecidable)
- **TrapDetector:** 48 enumerated trap types that catch specific hallucination patterns
- **Internal logic:** Measures `quantum_information_destroyed` — not actual quantum info, but information loss when forcing classical logic onto intuitionistic structures

### 2. AntiMorphism (immune.rs)

The core rejection unit. An `AntiMorphism` is a morphism that kills other morphisms.

- **EscapeStrategy:** How the system routes around a detected trap
- Loaded from JSONL, injected into the Forge's working memory

### 3. Bezdomny TrapDetector (bezdomny.rs)

Named after Ivan Bezdomny (Bulgakov's poet who went mad). Runtime trap detection using geometry entropy as the trigger metric.

### 4. AntibioticMemory (epistemic_immune.rs)

Pattern memory using **Aho-Corasick** multi-pattern string matching.

- Stores known "poison phrases" from past failures
- When prompt geometry entropy > threshold (default 0.7), injects historical antibodies as mandatory constraints
- Closed feedback loop: perception → entropy check → historical poison injection → codegen

### 5. Hamiltonian Antibody (hamiltonian_antibody.rs)

Logistic kinetics model for antibody concentration dynamics — how quickly the system can mount a defense, kill-rate curves, and decay.

### 6. Crystallizer → Pontius Pilate

Final judgment. Results written to `pontius_pilate_crystallizations.jsonl` for the UROS Compress feedback loop and DPO training pair extraction.

---

## What This Is NOT

- **Not quantum density matrix.** No ρ, no trace operations, no von Neumann entropy.
- **Not a neural network.** Pattern matching is deterministic (Aho-Corasick).
- The "quantum" references in l084 are **metaphorical** — intuitionistic logic has quantum-like properties (failure of excluded middle), but the implementation is classical.

---

## Key Files

| File | Module | Role |
|------|--------|------|
| `l084/epistemic_sieve.rs` | Sieve | Entry filter, trap detection |
| `l084/internal_logic.rs` | Sieve | Heyting algebra, information loss |
| `l108/immune.rs` | Immune | AntiMorphism, EscapeStrategy |
| `l108/bezdomny.rs` | Immune | TrapDetector runtime |
| `l108/epistemic_immune.rs` | Immune | AntibioticMemory, Aho-Corasick |
| `l108/hamiltonian_antibody.rs` | Immune | Kill-rate kinetics |
| `l108/antibody.rs` | Immune | Single antibody struct |
| `l108/antibody_system.rs` | Immune | Registry / collection |
| `l108/obstruction_map.rs` | Immune | H¹/H² obstruction mapping |
| `l108/crystallizer.rs` | Output | → pontius_pilate_crystallizations.jsonl |
| `l108/pontius_pilate.rs` | Output | Judgment layer |
| `l108/diamond_audit.rs` | Audit | Pass/fail verification |
| `l161/forge.rs` | Forge | Consumes immune output |
