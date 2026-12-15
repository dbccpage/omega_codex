---
problem_id: ANA000000002
title: "The Measure Problem in Quantum Gravity: Born Rule from Sheaf Structure"
date: 2026-02-16
status: OPEN
lambda_connections: [Lambda-060, Lambda-059, Lambda-054, Lambda-052, Lambda-051, Lambda-401]
categorical_operations: [sheaf, presheaf, kan_extension, adjunction, comonad, cohomology, decoherence_functional]
---

# ANA000000002: The Measure Problem in Quantum Gravity

## Problem Statement

**Why does the Born rule work?**

In standard quantum mechanics, the Born rule P(A) = |⟨ψ|A⟩|² is axiomatic. In quantum
gravity — particularly in causal set theory — there is no background spacetime to define
a Hilbert space on. The question: **can the probability measure on outcomes be derived
from the sheaf structure of quantum states over a causal set?**

## Prime Directive for Anomalon

> Define a **quantum presheaf** Q: Caus(C)^op → Hilb over a causal set C.
> Construct the **decoherence functional** D as a section of Q ⊗ Q* over C × C.
> Show that the **Born rule** emerges as the diagonal restriction Δ*(D).
> Prove that the **cohomological obstruction** H¹(C, Q) controls the classical/quantum boundary.

## The Structural Argument (Four Layers)

### Layer 1: Quantum Presheaf over (C, ≤)

Define Q: Caus(C)^op → Hilb assigning a local Hilbert space Q(x) to each causal
event x. Restriction maps are partial traces — going from a larger region to a
smaller one traces out lost degrees of freedom.

A quantum state is a global section of Q.

### Layer 2: Decoherence Functional as Sheaf Section

Sorkin's decoherence functional D: Ω × Ω → ℂ on pairs of histories (chains in C)
is a section of Q ⊗ Q* over C × C. The Born rule emerges as the diagonal restriction:

    Δ: C → C × C        (diagonal embedding)
    P(A) = Δ*(D)(A) = D(A, A)

This is a pullback of sheaf sections — pure category theory.

### Layer 3: Cohomological Obstruction

The obstruction to extending local probability assignments to global classical
ones lives in H¹(C, Q). When this vanishes, probabilities glue classically
(decoherence). When it doesn't, you get interference — the signature of quantum
behavior. The Born rule is the *best you can do* given non-trivial H¹.

### Layer 4: Lambda Connections

| Lambda | Role |
|--------|------|
| 060 (Causal sets) | Base category (C, ≤) — Rust + Python implementations |
| 054 (Comonads) | Cofree comonad on C gives "causal past" functor. Extract = local measurement, Extend = propagate measure through causal evolution |
| 059 (Conformal) | Malament: conformal ≅ causal. Born rule measure = conformal volume form × counting measure on C |
| 052 (Sheaves) | Presheaf + SheafCondition infrastructure for Q |
| 051 (Kan) | Kan extensions for approximation (Ran = best local approx of global) |
| 401 (Magic) | M_gap as finite-dimensional analog of decoherence functional |

## Falsifiable Prediction

If Q ⊗ Q* over C × C satisfies the Sorkin preclusion condition
(D(A,A) = 0 ⟹ A never occurs), then the Born rule follows from
the sheaf's descent data without being postulated.

Third-order interference terms vanish because of the causal set's local
finiteness — not by fiat.

## The Hard Part

Gleason's theorem already derives Born from non-contextuality in ≥3 dimensions.
The sheaf approach must show that the causal set structure *forces* the
non-contextuality condition — that it's geometric, not logical.

## Input/Output

**Input:** Categories of Manifolds (Caus), Hilbert Spaces (Hilb), Causal Sets.
**Operations:** Quantum presheaf, decoherence functional, diagonal restriction, Čech cohomology.
**Output:** A structural derivation of the Born rule from causal geometry.
