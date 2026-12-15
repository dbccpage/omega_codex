---
problem_id: ANA000000005
title: "The Snake Lemma: Exact Sequences and Connecting Homomorphisms"
date: 2026-02-16
status: OPEN
lambda_connections: [Lambda-056, Lambda-055, Lambda-050, Lambda-051]
categorical_operations: [functor, natural_transform, homology, limit_colimit]
---

# ANA000000005: The Snake Lemma

## Problem Statement

**Can we computationally verify the Snake Lemma and use it to build
the long exact sequence in homology?**

Given a commutative diagram of abelian groups with exact rows:

            f        g
    0 --> A ------> B ------> C --> 0
          |         |         |
        alpha      beta     gamma
          |         |         |
          v         v         v
    0 --> A' -----> B' -----> C' --> 0
            f'       g'

The Snake Lemma produces an exact sequence:

    0 --> ker(alpha) --> ker(beta) --> ker(gamma)
      --delta-->
        coker(alpha) --> coker(beta) --> coker(gamma) --> 0

where delta is the **connecting homomorphism** (the "snake").

## Prime Directive for Anomalon

> Implement abelian group morphisms over Z^n.
> Implement kernel, cokernel, image, and coimage functors.
> Implement the connecting homomorphism (snake map) delta.
> Verify the Snake Lemma computationally for arbitrary diagrams.
> Build the long exact sequence in homology from short exact
> sequences of chain complexes.

## The Structural Argument (Five Layers)

### Layer 1: Abelian Groups and Morphisms

Objects: Finitely generated free abelian groups Z^n.
Morphisms: Integer matrices M: Z^n --> Z^m.

Key functors:
    ker(f)   = {x in A : f(x) = 0}           (nullspace)
    coker(f) = B / im(f)                       (quotient)
    im(f)    = {f(x) : x in A}               (column space)
    coim(f)  = A / ker(f)                     (row space)

First isomorphism theorem: coim(f) ≅ im(f).

### Layer 2: Exact Sequences

A sequence A -f-> B -g-> C is EXACT at B iff im(f) = ker(g).

SHORT EXACT SEQUENCE: 0 --> A -f-> B -g-> C --> 0
    - f is injective (ker f = 0)
    - g is surjective (coker g = 0)
    - im(f) = ker(g)

### Layer 3: The Snake Lemma

Given a morphism (alpha, beta, gamma) between two short exact sequences:

    (f, g): 0 --> A --> B --> C --> 0
    (f', g'): 0 --> A' --> B' --> C' --> 0

The snake lemma asserts:

1. There exist natural maps:
    ker(alpha) -f*-> ker(beta) -g*-> ker(gamma)
    coker(alpha) -f'*-> coker(beta) -g'*-> coker(gamma)

2. There exists a connecting homomorphism delta: ker(gamma) --> coker(alpha)
   defined by: for c in ker(gamma), lift to b in B via g, push down
   beta(b) in B', pull back to a' in A' via f', project to coker(alpha).

3. The resulting 6-term sequence is EXACT:
    0 --> ker(alpha) --> ker(beta) --> ker(gamma)
      --> coker(alpha) --> coker(beta) --> coker(gamma) --> 0

### Layer 4: Long Exact Sequence in Homology

A short exact sequence of chain complexes:

    0 --> A_* --> B_* --> C_* --> 0

induces a long exact sequence in homology:

    ... --> H_n(A) --> H_n(B) --> H_n(C) -delta-> H_{n-1}(A) --> ...

The connecting homomorphism delta comes from the Snake Lemma applied
to the commutative diagram:

    A_n / ker(d^A_n) --> B_n / ker(d^B_n) --> C_n / ker(d^C_n)
            |                   |                   |
            v                   v                   v
    ker(d^A_{n-1})  --> ker(d^B_{n-1})  --> ker(d^C_{n-1})

### Layer 5: Lambda Connections

| Lambda | Role |
|--------|------|
| 056 (Homology) | Chain complexes and boundary maps. Snake lemma builds on homology. |
| 055 (Operads)  | Composition of morphisms. The snake map is an operadic composition. |
| 050 (Yoneda)   | ker and coker are representable functors. |
| 051 (Kan)      | The long exact sequence is a Kan extension from pairs to sequences. |

## Falsifiable Predictions

1. The 6-term snake sequence is exact at every position (6 exactness checks)
2. The connecting homomorphism is natural (commutes with morphisms of diagrams)
3. ker-coker sequence from ANY morphism of short exact sequences is exact
4. The long exact sequence in homology is exact at every position
5. Euler characteristic is additive: chi(B) = chi(A) + chi(C) for SES

## The Hard Part

The implementation must:
1. Compute kernels and cokernels of integer matrices via Smith normal form
2. Construct the connecting homomorphism (diagram chase) algorithmically
3. Verify exactness: im(f) = ker(g) at each position in the snake sequence
4. Build the long exact sequence from a short exact sequence of chain complexes

## References

- Mac Lane, "Categories for the Working Mathematician" (1971), Chapter VIII
- Hatcher, "Algebraic Topology" (2002), Section 2.1 (long exact sequence)
- Weibel, "An Introduction to Homological Algebra" (1994), Chapters 1-2
- Lang, "Algebra" (2002), Chapter III
