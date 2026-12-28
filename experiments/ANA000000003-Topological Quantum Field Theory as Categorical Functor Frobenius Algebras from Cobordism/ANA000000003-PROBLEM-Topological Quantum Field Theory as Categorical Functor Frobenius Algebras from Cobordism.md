---
problem_id: ANA000000003
title: "Topological Quantum Field Theory as Categorical Functor: Frobenius Algebras from Cobordism"
date: 2026-02-16
status: OPEN
lambda_connections: [Lambda-055, Lambda-056, Lambda-050, Lambda-051, Lambda-052]
categorical_operations: [functor, natural_transform, operad, homology, limit_colimit, yoneda]
---

# ANA000000003: TQFT as Categorical Functor

## Problem Statement

**What is a Topological Quantum Field Theory, categorically?**

The Atiyah-Segal axioms (1988) define a TQFT as a symmetric monoidal functor:

    Z: nCob --> Vect_k

from the category of n-dimensional cobordisms to the category of
vector spaces over a field k. This is not a conjecture -- it is a
**definition** with a **classification theorem**:

> **Theorem (Folklore / Abrams 1996 / Kock 2004):**
> 2-dimensional TQFTs over k are equivalent to commutative Frobenius
> algebras over k.

This means: every 2D TQFT is uniquely determined by a single vector
space A with multiplication mu: A (x) A --> A, unit eta: k --> A,
comultiplication delta: A --> A (x) A, and counit epsilon: A --> k
satisfying the Frobenius relation.

## Prime Directive for Anomalon

> Implement the category **2Cob** of 2-dimensional cobordisms.
> Implement **symmetric monoidal functors** from 2Cob to Vect.
> Show that any such functor is uniquely determined by a
> **commutative Frobenius algebra**.
> Verify the classification theorem computationally.

## The Structural Argument (Five Layers)

### Layer 1: The Category 2Cob

Objects: Closed 1-manifolds (disjoint unions of circles S^1).
Represented by non-negative integers n (= n disjoint circles).

Morphisms: Oriented 2-dimensional cobordisms between them.
These are compact oriented surfaces with boundary.

GENERATORS (Kock 2004, Theorem 1.4.25):
Every morphism in 2Cob is a composition of five generators:

    mu:      S^1 u S^1 --> S^1     (pair of pants: multiplication)
    eta:     emptyset --> S^1       (disk: unit)
    delta:   S^1 --> S^1 u S^1     (copair of pants: comultiplication)
    epsilon: S^1 --> emptyset       (codisk: counit)
    twist:   S^1 u S^1 --> S^1 u S^1  (swap)

RELATIONS:
    - Associativity: mu . (mu x id) = mu . (id x mu)
    - Unit: mu . (eta x id) = id = mu . (id x eta)
    - Coassociativity: (delta x id) . delta = (id x delta) . delta
    - Counit: (epsilon x id) . delta = id = (id x epsilon) . delta
    - Frobenius: (mu x id) . (id x delta) = delta . mu = (id x mu) . (delta x id)
    - Commutativity: mu . twist = mu

### Layer 2: Frobenius Algebras

A commutative Frobenius algebra (A, mu, eta, delta, epsilon) is:
    - A finite-dimensional vector space A
    - mu: A (x) A --> A (associative, commutative multiplication)
    - eta: k --> A (unit)
    - delta: A --> A (x) A (comultiplication)
    - epsilon: A --> k (counit)
    - Frobenius condition: (mu (x) id)(id (x) delta) = delta . mu

The key example: A = k[x]/(x^n) with:
    mu(x^i, x^j) = x^{i+j} if i+j < n, else 0
    eta(1) = 1
    delta(x^k) = sum_{i+j=k} x^i (x) x^j
    epsilon(x^k) = 1 if k = n-1, else 0

### Layer 3: The Classification Theorem

The functor Z: 2Cob --> Vect is determined by:
    Z(S^1) = A                  (vector space)
    Z(mu) = mu_A: A (x) A --> A (multiplication)
    Z(eta) = eta_A: k --> A     (unit)
    Z(delta) = delta_A          (comultiplication)
    Z(epsilon) = epsilon_A      (counit)

The Frobenius relation is FORCED by the topology:
the surface (mu x id)(id x delta) is homeomorphic to
delta . mu, which is homeomorphic to (id x mu)(delta x id).
All three are the "pair of pants with one leg split."

### Layer 4: Topological Invariants

For a closed surface Sigma_g of genus g:

    Z(Sigma_g) = epsilon . mu^{g} . delta^{g} . eta
               = dim(A) * (eigenvalue sum)

Specifically: Z(Sigma_g) = sum_i lambda_i^{2-2g}

where lambda_i are eigenvalues of the handle operator h = mu . delta.
This is a TOPOLOGICAL INVARIANT: it depends only on genus.

### Layer 5: Lambda Connections

| Lambda | Role |
|--------|------|
| 055 (Operads) | 2Cob generators form an operad. Composition = surface gluing. |
| 056 (Homology) | Betti numbers of surfaces are topological invariants that Z must respect. |
| 050 (Yoneda) | The representable functor Hom(S^1, -) on 2Cob encodes all invariants. |
| 051 (Kan) | Kan extension from generators to all of 2Cob = unique TQFT extension. |
| 052 (Sheaf) | TQFT is a sheaf on the cobordism site: cutting a surface gives descent. |

## Falsifiable Predictions

1. Z(Sigma_g) = sum_i lambda_i^{2-2g} for all g >= 0
2. Z(S^2) = dim(A) (sphere = trace of identity)
3. Z(T^2) = dim(A) (torus = trace of handle)... only for semisimple A
4. The Frobenius relation is the UNIQUE condition ensuring Z(Sigma) is
   independent of the decomposition of Sigma into generators
5. Non-semisimple Frobenius algebras give Z(Sigma_g) = 0 for g >> 0

## The Hard Part

The implementation must:
1. Represent cobordisms as compositions of generators (surface decomposition)
2. Verify that the Frobenius relation ensures topological invariance
3. Compute Z(Sigma_g) for arbitrary genus and arbitrary Frobenius algebra
4. Show that the classification is COMPLETE: every TQFT arises this way

## Input/Output

**Input:** Categories 2Cob (cobordisms), Vect_k (vector spaces over k).
**Operations:** Symmetric monoidal functors, Frobenius algebra axioms, surface decomposition.
**Output:** A computational proof that 2D TQFTs = commutative Frobenius algebras.

## References

- Atiyah, "Topological quantum field theories" (1988)
- Kock, "Frobenius Algebras and 2D Topological Quantum Field Theories" (2004)
- Abrams, "Two-dimensional topological quantum field theories and Frobenius algebras" (1996)
- Baez & Dolan, "Higher-dimensional algebra and TQFT" (1995)
- Quinn, "Lectures on axiomatic TQFT" (1995)
