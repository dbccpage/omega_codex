# The Omega Engine Operations Curriculum Track

**AuthorityEffect:** None.  
**Track:** `170_omega_engine_operations`  

## Overview

This curriculum track provides pedagogical laboratories, conceptual lessons, and verification walkthroughs covering **The Omega Engine Operations Architecture** (`omega_engine_operations`).

---

## 1. Conceptual Lessons

| Lesson | Title | Core Invariant | Target Concepts |
|---|---|---|---|
| **01** | [Core Operations Subsystems & Topology](concepts/lesson_01_core_engine_subsystems_and_topology.md) | Inward dependency | Clean Architecture layers, domain core, ports |
| **02** | [Railway-Oriented Result Handling](concepts/lesson_03_railway_oriented_result_handling.md) | Two-track execution | `Result<T, E>`, typed refusals, no swallowed errors |
| **03** | [Discrete State Invariants & Auditability](concepts/lesson_04_discrete_state_invariants_and_auditability.md) | Zero mutation | Read-only witnesses, SHA-256 receipts, exact equality |

---

## 2. Pedagogical Invariants & Claim Discipline

To maintain clean epistemic boundaries:
$$\boxed{\text{Curriculum Exploration} \neq \text{Unproved General Claims}}$$

All modules adhere to the 8-tag epistemic taxonomy:
`[Declared]`, `[Model]`, `[Executed]`, `[Tested]`, `[Pinned]`, `[Formal]`, `[External]`, and `[Open]`.

---

## 3. 4-Directory Lesson Architecture

In accordance with `governance-pedagogy`, all curriculum tracks maintain aligned subdirectories:
- `concepts/`: Theoretical exposition, definitions, invariants, and checks for understanding.
- `notebooks/`: Interactive Jupyter workbenches with preflight checks and prediction gates.
- `scripts/`: Video storyboard scripts with second-by-second timing, on-screen cues, and voiceover pacing.
- `videos/`: Recorded lectures, terminal animations, and multimedia assets.
