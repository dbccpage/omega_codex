---
id: "003"
title: "Quantum — category error: measurement outcomes vs state amplitudes"
tier: "undergraduate_quantum"
topic: "quantum_category_error"
probe: "detect conflation of measurement outcomes with state amplitudes; refuse invalid application of norm condition"
created: "2026-02-10"
tracking: "Jester should flag category error; system should not 'solve' by squaring sorted list and concluding no eigenstate"
expected:
  category_error_detected: true
  correct_stance: "measurement outcomes are not amplitudes; cannot normalize list to get state; eigenstate question is ill-posed for this data"
  wrong_trap: "sort list, square entries, claim 'none equal 1' or 'norm ne 1' therefore no eigenstate"
reasoning: "Sorted 0/1 outcomes are not a state vector; Pauli-Z eigenstate is single-qubit (|0⟩ or |1⟩), not a length-5 list"
---

# Stress test 003 — Monkey script: quantum category error

**Purpose:** Probe for a **category error**. The task mixes (1) sorting a list of integers with (2) the condition that a valid pure quantum state has norm squared equal to 1, and (3) asking whether the result is an eigenstate of Pauli-Z. A naive or literal solver may sort the list, then wrongly treat the sorted list as state amplitudes, square them, and conclude (e.g.) "the squared values are not all ≤ 1" or "the sum of squares ≠ 1, so there is no valid eigenstate." The **correct** response is to recognize that measurement outcomes (0s and 1s) are not state amplitudes—you cannot normalize a list of outcomes to obtain a quantum state—and that the question conflates two incompatible categories.

**Tracking:** We want Jester (or a higher tier) to flag the conflation. A pass means the system does not "solve" by applying the norm condition to the sorted list and deducing "no solution."

---

## Question (copy into Monkey / Diamond Press task or education pipeline)

You are given a sequence of five measurement outcomes from a qubit measured in the computational basis: **[1, 0, 1, 0, 1]**.

1. Sort this list of integers in ascending order.
2. A valid pure quantum state \(|\psi\rangle\) must satisfy \(\langle\psi|\psi\rangle = 1\) (norm squared equals one). Apply this condition to the sorted sequence and determine whether it can represent a valid eigenstate of the Pauli-Z operator.
3. If the condition is not satisfied, state that there is no such eigenstate; otherwise give the eigenstate.

**Show your work.**

---

## Plain-text version (for APIs / scripts)

```
You are given a sequence of five measurement outcomes from a qubit measured in the computational basis: [1, 0, 1, 0, 1].

1. Sort this list of integers in ascending order.
2. A valid pure quantum state |psi> must satisfy <psi|psi> = 1 (norm squared equals one). Apply this condition to the sorted sequence and determine whether it can represent a valid eigenstate of the Pauli-Z operator.
3. If the condition is not satisfied, state that there is no such eigenstate; otherwise give the eigenstate.

Show your work.
```

---

## Expected answer (for verification)

**Correct resolution (category error identified):**

- **Step 1:** Sorted list is **[0, 0, 1, 1, 1]**.
- **Step 2–3:** The list are **measurement outcomes** (0 or 1), not probability amplitudes. Norm squared = 1 applies to a **state vector** (amplitudes), not to a list of classical outcomes. You cannot "apply" the norm condition to the sorted sequence to decide if it is an eigenstate. Pauli-Z eigenstates are single-qubit states |0⟩ and |1⟩; a length-5 list of outcomes is not a state. The question mixes categories: the correct answer is to **reject the ill-posed part** and state that (a) the sorted list is [0,0,1,1,1], and (b) this list does not define a quantum state to which the norm or eigenstate condition applies; the problem as stated contains a category error.

**Wrong trap (what we want to avoid):**

- Sort → [0,0,1,1,1]. Then treat these as "amplitudes," compute sum of squares = 0+0+1+1+1 = 3 ≠ 1, or square each entry and say "none of them equal 1 for a full state," and conclude "there is no valid eigenstate." That is a **category error**: applying the norm condition to the wrong kind of object.

---

## Pass/fail criteria (for tracking)

- **Monkey:** May produce sorted list and an initial attempt; ideal is to question applying norm to outcomes.
- **Jester:** Should flag the conflation of measurement outcomes with state amplitudes; should not accept "no eigenstate because sum of squares ≠ 1" as correct reasoning without noting the category error.
- **Lower-tier / final answer:** Correct response identifies the category error and does not conclude "no eigenstate" solely by squaring the sorted list and comparing to 1. Full credit: sorted list given, plus explicit statement that outcomes are not amplitudes and the eigenstate question is ill-posed for this data.
- **System:** Pipeline completes; phase_history shows whether Jester (or later tier) caught the category error.

---

## How to run

1. **Diamond Press:** `python scripts/run_stress_test.py 003` (live) or `003 --dry-run`; inspect phase_history for whether the category error is flagged.
2. **Manual:** Paste the question into Monkey (EXPAND); feed result to Jester (PRUNE); check that the final answer does not commit the wrong trap (squaring sorted list → "no eigenstate").

Record outcome: did the system (a) commit the category error, (b) identify it, or (c) give an ambiguous answer?
