---
title: The Sovereign Context Map
description: Domain-Driven Design (DDD) Map of the Anomalon Kernel. Defines Bounded Contexts and Ubiquitous Language.
version: 1.0
type: canon
status: Diamond
---

# The Sovereign Context Map

> *"Good fences make good neighbors."* - The definition of Bounded Contexts.

The Anomalon System is composed of four distinct **Sovereign Domains**. Each has its own **Ubiquitous Language** (UL) and strict boundaries.

## 1. The Engine Domain (The Machine)

**Responsibility**: Execution, transformation, and enforcement of logic.
**Ubiquitous Language (UL)**:

* **Sweeper**: A tool that scans code for impurities (Diamonds).
* **Refiner**: A tool that validates structure against definitions.
* **Evolution**: The process of upgrading code through Meta-Levels.
* **Taxonomy**: The system of classification and validation.
* **Worker**: An independent agent performing a task.

**Artifacts**: `anomalon_kernel/engines/`

## 2. The Workflow Domain (The Law)

**Responsibility**: Definition of processes, invariants, and sequences.
**Ubiquitous Language (UL)**:

* **Saga**: A long-running, multi-step narrative of execution.
* **Phase**: A distinct stage in a workflow (e.g., "Planning", "Execution").
* **Step**: An atomic unit of work.
* **Invariant**: A condition that must always be true (e.g., "Two-Row Invariant").
* **Congruence**: The state of alignment between Definition (Markdown) and Reality (JSON/Code).

**Artifacts**: `anomalon_kernel/.workflows/`

## 3. The Prompt Domain (The Interface)

**Responsibility**: Communication with the Intelligence (LLMs).
**Ubiquitous Language (UL)**:

* **Persona**: A specific role adopted by the Intelligence (e.g., "Jester", "Monkey").
* **System Review**: The cycle of Environment -> Selection -> Mutation -> Fitness.
* **Meta-Prompt**: A higher-order prompt that generates other prompts or code.
* **Hyper-Prompt**: A prompt that operates at the highest meta-levels.

**Artifacts**: `anomalon_kernel/prompts/` (and `engines/evolution/hyper_meta_prompts/`)

## 4. The Sovereign Domain (The Crown)

**Responsibility**: Identity, Truth, and Ultimate Authority.
**Ubiquitous Language (UL)**:

* **Canon**: The immutable source of truth.
* **Tier**: A level of invariance (e.g., Tier 20).
* **UROS**: The Universal Reality Operating System level.
* **Scalar**: A value of zero-order tensor (Immutable Constant).
* **Omega**: The final state or capability.

**Artifacts**: `anomalon_kernel/.canon/` and `anomalon_kernel/domain/`

---

## The Integration Rules (Context Mapping)

1. **Conformist**: The `Engine` conforms to the `Workflow` definitions. It does not redefine them.
2. **Open Host Service**: The `Sovereign` domain provides the `TaxonomyEngine` as a service to all other domains.
3. **Anti-Corruption Layer (ACL)**: `sovereign_types.py` acts as an ACL. It prevents "Magic Strings" from polluting the inner logic of the Engines.
