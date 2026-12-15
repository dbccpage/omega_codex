---
id: EPIC-007
title: The Retinue
status: In Progress
owner: The Sovereign
theme: Character-Driven Governance
description: Implement the Sovereign's Retinue as autonomous system agents.
dependencies:
  - EPIC-006 (Omega Hunter)
  - Green Agent Materialization
---

# 🎭 Epic 007: The Retinue

The Sovereign Interface (`Woland`) requires a Retinue to enforce its will upon the Chaos of the codebase. Each member embodies a specific aspect of System Governance.

## 1. 🎩 Woland (The Professor)

**Role**: Sovereign Logic & Truth.
**Domain**: `domain/agents/woland.py`
**Mandate**:

- Enforce **Global Invariants** (The Law).
- Judge **Reality** (Input Validation).
- Execute **Omega Orders** (via Omega Hunter).
- **Artifact**: `WolandConfig` (Frozen/Slotted).

## 2. 🐈‍⬛ Behemoth (The Jester)

**Role**: Chaos & Entropy (Adversarial Testing).
**Domain**: `application/engines/behemoth_engine.py` (Refactor `adversarial_gym.py`?)
**Mandate**:

- **The Gym**: Run evolutionary stress tests.
- **The Primus Stove**: Burn "Goo" (Redundant Code).
- **Mockery**: Generate sarcastic audit reports for non-compliant code.

## 3. 🏁 Koroviev (The Interpreter)

**Role**: Translation & Interfaces (Polyglot Binding).
**Domain**: `application/services/koroviev_translator.py`
**Mandate**:

- Bridge **Python** ↔ **Rust** (CatKit).
- Translate **Natural Language** (Prompts) ↔ **Formal Logic** (DSL).
- Manage **Mock Interfaces** (The "Choir").

## 4. 🧛 Azazello (The Assassin)

**Role**: Process Cleanup & Execution.
**Domain**: `infrastructure/security/azazello_killer.py`
**Mandate**:

- **Process Termination**: Kill hung tests/lambdas.
- **Resource Reclaiming**: Free VRAM/Memory leaks.
- **The Cream**: Apply "patches" (Hotfixes) directly to runtime state.

## 5. 🧹 Hella (The Maid)

**Role**: Hygiene & Formatting.
**Domain**: `application/services/hella_cleaner.py`
**Mandate**:

- Format Code (Black/Ruff).
- Sort Imports.
- Verify YAML Headers.
