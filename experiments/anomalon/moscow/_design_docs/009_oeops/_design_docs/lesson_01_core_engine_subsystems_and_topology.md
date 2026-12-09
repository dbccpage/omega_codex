---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 01: Core Engine Subsystems and Topology"
kind: pedagogical-lesson
track: 170_the_omega_engine
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 01: Core Engine Subsystems and Topology

**AuthorityEffect:** None.  
**Track:** 170_the_omega_engine  
**Governing Rule:** [`.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/architecture/rl_clean_architecture_and_subsystem_governance.md)  

---

## 1. Pedagogical Objective

In this lesson, you will explore the layered Clean Architecture topology of the Omega Engine, understanding how presentation layers, use cases, domain cores, and infrastructure adapters interact under inward-only dependency rules.

---

## 2. Inward Dependency Topology

The Omega Engine separates business logic from infrastructure using a concentric layer model:

$$\text{Frontend} \longrightarrow \text{Use Cases} \longrightarrow \text{Domain Core} \longleftarrow \text{Infrastructure}$$

1. **Domain Core (`domain/`):**  
   Contains pure entities, value objects, and discrete state machines. Has zero dependencies on outer layers or external libraries.
2. **Use Cases (`use_cases/`):**  
   Orchestrates application workflows and executes domain logic. Depends exclusively on `domain/`.
3. **Infrastructure (`infrastructure/`):**  
   Implements domain interfaces (`ports.py`), such as persistence, file system IO, and external providers.
4. **Controllers & Frontend (`controllers/`, `frontend/`):**  
   Provides CLI, API, or web interfaces. Injects infrastructure implementations into use cases.

---

## 3. Check for Understanding

1. **Can a module in `domain/` import an implementation from `infrastructure/`?**  
   *Answer:* No. The inward dependency rule forbids domain modules from importing or depending on infrastructure.
2. **How does a use case access external storage?**  
   *Answer:* Through an abstract domain port (protocol), with the concrete infrastructure injected at runtime.

---

## 4. Claim Hygiene Summary

1. **What it supports:** Structural boundaries and inward-only dependencies across engine layers.
2. **What it does not support:** Does not claim that layer isolation alone prevents runtime domain logic bugs.
3. **Narrowest defensible claim:** Layered topology isolates core domain rules from external framework changes.
4. **Next test needed:** Sovereign Rust delegation and FFI boundaries in Lesson 02.
