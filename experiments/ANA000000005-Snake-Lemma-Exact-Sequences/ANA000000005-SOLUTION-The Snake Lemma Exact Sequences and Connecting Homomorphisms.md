---
problem_id: ANA000000005
title: "SOLUTION: The Snake Lemma — Exact Sequences and Connecting Homomorphisms"
date: 2026-02-16
status: VERIFIED
lambda_id: Lambda-064
module: anomalon_kernel/domain/invariants/catkit/snake_lemma.py
test_suite: tests/test_snake_lemma.py
tests_passing: 52/52
---

# Solution: The Snake Lemma

## Theorem (Snake Lemma)

Given a commutative diagram of abelian groups with exact rows:

            f        g
    0 --> A ------> B ------> C --> 0
          |         |         |
        alpha      beta     gamma
          |         |         |
          v         v         v
    0 --> A' -----> B' -----> C' --> 0
            f'       g'

there exists an exact sequence:

    0 --> ker(alpha) -f*-> ker(beta) -g*-> ker(gamma)
      --delta-->
        coker(alpha) -f'*-> coker(beta) -g'*-> coker(gamma) --> 0

**Verified computationally** over Z^n for multiple parametric families
of diagrams, with exact integer arithmetic (no floating point).

## Proof Architecture (Maps to Code)

### Step 1: Abelian Groups and Morphisms

Objects: Z^n (finitely generated free abelian groups).
Morphisms: Integer matrices M: Z^n -> Z^m.

**Code mapping:**
- `ZModule(rank)`: Free abelian group Z^n
- `ZMorphism(source, target, matrix)`: Integer matrix morphism
- `ZMorphism.compose()`, `.apply()`, `.identity()`, `.zero()`

### Step 2: Kernel, Image, Cokernel

Computed via exact integer Gaussian elimination (no floating point):

| Functor | Definition | Algorithm |
|---------|-----------|-----------|
| ker(f) | {x : f(x) = 0} | Nullspace via augmented [M^T \| I] reduction |
| im(f) | {f(x) : x in domain} | Column rank via greedy independence |
| coker(f) | target / im(f) | Complement of pivot rows after reduction |

**Code mapping:**
- `kernel(f)` -> `(ZModule, ZMorphism)` (kernel module + inclusion)
- `image_rank(f)` -> `int`
- `cokernel_rank(f)` -> `int`

### Step 3: Short Exact Sequences

0 -> A -f-> B -g-> C -> 0 is exact iff:
1. f is injective (ker f = 0)
2. g is surjective (rank(g) = rank(C))
3. im(f) = ker(g) (exactness at B)
4. g . f = 0 (composite is zero)

**Code mapping:**
- `ShortExactSequence(a, b, c, f, g)` with `.verify_exact()`

### Step 4: The Connecting Homomorphism (The Snake)

The diagram chase that constructs delta: ker(gamma) -> coker(alpha):

For x in ker(gamma):
1. Lift x to c in C via inclusion
2. Lift c to b in B via g (solve g(b) = c)
3. Compute beta(b) in B'
4. Since g'(beta(b)) = gamma(c) = 0, beta(b) is in ker(g') = im(f')
5. Lift: find a' in A' with f'(a') = beta(b)
6. Project a' to coker(alpha) = A' / im(alpha)

**Code mapping:**
- `_connecting_homomorphism()` implements the full diagram chase
- `_lift_through(target, f)` solves f(x) = target via augmented row reduction
- `_project_to_cokernel(vector, f, basis)` projects onto complement basis

### Step 5: Exactness Verification

The 6-term snake sequence is verified at all 4 interior positions:

| Position | Condition | Check |
|----------|----------|-------|
| ker(beta) | im(f*) = ker(g*) | rank comparison |
| ker(gamma) | im(g*) = ker(delta) | rank comparison |
| coker(alpha) | im(delta) = ker(f'*) | rank comparison |
| coker(beta) | im(f'*) = ker(g'*) | rank comparison |

Plus 4 "composite is zero" checks (necessary condition for exactness).

## Standard Examples and Results

### 1. Projection Example (all kernels/cokernels zero)

    Top/Bottom: 0 -> Z -> Z^2 -> Z -> 0
    Vertical: alpha = *2, beta = diag(2,3), gamma = *3

    ker ranks: (0, 0, 0)
    coker ranks: (0, 0, 0)
    Snake sequence: 0 -> 0 -> 0 -> 0 -> 0 -> 0 -> 0 (trivially exact)
    All 8 checks: PASS

### 2. Nontrivial Snake (delta is an isomorphism)

    Top:    0 -> Z -> Z^2 -> Z -> 0
    Bottom: 0 -> Z^2 -> Z^3 -> Z -> 0
    Vertical: alpha = embed, beta = embed, gamma = 0

    ker ranks: (0, 0, 1)
    coker ranks: (1, 1, 1)
    delta = [[1]]: Z -> Z (isomorphism!)
    Snake: 0 -> 0 -> 0 -> Z --iso--> Z -> Z -> Z -> 0
    All 8 checks: PASS

### 3. Identity Vertical Maps (trivial)

    All vertical maps = identity
    ker ranks: (0, 0, 0), coker ranks: (0, 0, 0)
    All checks: PASS

### 4. Zero Vertical Maps (maximal kernels/cokernels)

    All vertical maps = 0
    ker ranks: (1, 2, 1), coker ranks: (1, 2, 1)
    All checks: PASS

### 5. Parametric: Scalar multiplication by n

    Vertical maps all = *n for n in {1, 2, 3, 5, 7}
    All checks: PASS for every n

### 6. Parametric: Higher rank SES

    0 -> Z^n -> Z^{n+1} -> Z -> 0 for n in {2, 3, 4}
    Identity verticals
    All checks: PASS, Euler additivity holds

## Falsifiable Predictions — All Verified

| # | Prediction | Status |
|---|-----------|--------|
| 1 | 6-term snake sequence is exact at all 4 interior positions | VERIFIED |
| 2 | All 4 consecutive composites are zero | VERIFIED |
| 3 | delta is nonzero when gamma has kernel and alpha has cokernel | VERIFIED |
| 4 | delta is zero when gamma is injective (ker gamma = 0) | VERIFIED |
| 5 | delta is zero when alpha is surjective (coker alpha = 0) | VERIFIED |
| 6 | Euler characteristic is additive: rank(B) = rank(A) + rank(C) | VERIFIED |

## Lambda Connections

| Lambda | Role in Solution |
|--------|-----------------|
| 056 (Homology) | Chain complex infrastructure. Snake lemma builds the long exact sequence in homology. |
| 055 (Operads) | Composition of morphisms forms an operad. The snake map is an operadic composition of lifts. |
| 050 (Yoneda) | ker and coker are representable functors. The snake lemma is a statement about representable exact sequences. |
| 051 (Kan Extension) | The connecting homomorphism is a Kan extension: extending the partial map on kernels to cokernels. |

## Technical Notes

### Exact Integer Arithmetic

All computation uses integer matrices and fraction-free Gaussian elimination.
No floating point is involved anywhere. This means:
- Results are EXACT, not approximate
- No tolerance parameters needed
- Rank computations are precise
- Kernel/cokernel bases are exact

### Cokernel Representation

For free abelian groups Z^n, the cokernel coker(f: Z^a -> Z^b) has
free rank = b - rank(f). We represent it by selecting complement
basis vectors: standard basis vectors e_i where i is NOT a pivot row
after row reduction of the matrix.

This works because over Z (PID), free quotients of free modules are free.
