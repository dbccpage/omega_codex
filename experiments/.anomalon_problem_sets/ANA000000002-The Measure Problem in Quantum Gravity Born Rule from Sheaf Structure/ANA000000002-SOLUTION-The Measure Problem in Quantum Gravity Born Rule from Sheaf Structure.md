---
problem_id: ANA000000002
title: "SOLUTION: Born Rule from Sheaf Structure over Causal Sets"
date: 2026-02-16
status: PROOF-SKETCH
---

# Solution: Born Rule from Sheaf Structure

## Theorem (Main Result)

Let (C, ≤) be a locally finite causal set with geometric sheaf F satisfying
the manifold-likeness criterion (ANA000000001). Define the quantum presheaf
Q: Caus(C)^op → Hilb and decoherence functional D ∈ Γ(C × C, Q ⊗ Q*).

**Then:**
1. The Born rule P(A) = D(A, A) emerges as the diagonal restriction Δ*(D).
2. Classical probability (Kolmogorov axioms) holds iff H¹(C, Q) = 0.
3. Quantum interference arises from non-trivial H¹ cocycles.
4. Third-order interference vanishes due to local finiteness of C.

## Proof Architecture (Maps to Code)

### Step 1: Quantum Presheaf Construction

For each causal event x ∈ C, assign a finite-dimensional Hilbert space:

    Q(x) = ℂ^{d(x)}

where d(x) = |past(x)| (cardinality of the causal past). The restriction maps are:

    ρ_{x,y}: Q(x) → Q(y)  for y ≤ x
    ρ_{x,y} = partial trace over degrees of freedom in past(x) \ past(y)

**Implementation:** In finite dimension, the partial trace from ℂ^n to ℂ^m (m ≤ n)
is the matrix that sums over the traced-out indices. For computational tractability,
we represent states as density matrices ρ ∈ ℂ^{d×d} and restrictions as
partial-trace operations.

**Code mapping:**
- `QuantumPresheaf(causal_set)` builds Q from CausalSet
- `.local_hilbert_space(event)` returns dimension d(x)
- `.restriction(x, y)` returns the partial trace map
- `.global_section(state_vector)` checks consistency across all restrictions

### Step 2: Decoherence Functional

The decoherence functional D is a bilinear form on histories:

    D(α, β) = ⟨ψ_init | T†(α) T(β) | ψ_init⟩

where T(α) is the transition amplitude along chain α. In sheaf language:

    D ∈ Γ(C × C, Q ⊗ Q*)

is a global section of the product sheaf. The diagonal gives probabilities:

    P(α) = D(α, α) = |T(α)|²    (Born rule)

**Key insight:** D(α, α) ≥ 0 follows from the sheaf structure (positive-definite
inner product on each fiber). The Born rule is not postulated — it's the
**positivity of the diagonal of a Hermitian form**.

**Code mapping:**
- `DecoherenceFunctional(quantum_presheaf, initial_state)` builds D
- `.evaluate(chain_a, chain_b)` computes D(α, β)
- `.born_probability(chain)` computes D(α, α) = P(α) (diagonal restriction)
- `.interference(chain_a, chain_b)` computes Re(D(α, β)) (off-diagonal = interference)

### Step 3: Čech Cohomology and Classical Limit

Define the Čech cochain complex:

    C⁰(C, Q) → C¹(C, Q) → C²(C, Q) → ...

where:
- C⁰: local probability assignments {p_x} at each event
- C¹: differences on overlaps (transition functions)
- The coboundary δ: C⁰ → C¹ is δ(p)_{xy} = ρ_{x,y}(p_x) - p_y

**H¹(C, Q) = ker(δ¹) / im(δ⁰)**

- H¹ = 0: local probabilities glue to a global classical measure (decoherence)
- H¹ ≠ 0: obstruction to classical gluing = quantum interference

**Code mapping:**
- `CechCohomology(quantum_presheaf)` builds the cochain complex
- `.coboundary(cochain)` applies δ
- `.h1_dimension()` computes dim H¹
- `.is_classical()` returns True iff H¹ = 0
- `.obstruction_cocycles()` returns generators of H¹

### Step 4: Comonadic Propagation (Lambda-054)

The cofree comonad on C gives the "causal past" functor:

    W(x) = (x, past(x))

with:
- extract(W(x)) = x (local observation)
- extend(f)(W(x)) = f applied at every event seeing its past

The Born rule measure propagates via extend:

    extend(born_probability)(W(x)) = P(x | past(x))

This is the **conditional probability given causal history** — exactly what
quantum mechanics computes via the projection postulate.

**Code mapping:**
- Build `Cofree` over causal set using `scored_cofree`
- `extract` = local Born probability at focused event
- `extend(born_rule)` = propagate Born probabilities through causal evolution

### Step 5: Conformal Volume and Counting Measure (Lambda-059)

By Malament's theorem, conformal structure determines causal structure.
The natural measure on a causal set is:

    μ(A) = Σ_{x∈A} V(x)

where V(x) is the conformal volume element estimated from Myrheim-Meyer
dimension and Benincasa-Dowker curvature (already in Lambda-060).

The Born rule measure P(A) should be *absolutely continuous* with respect
to μ(A). If it isn't, the state is "non-geometric" (pure quantum, no
classical spacetime interpretation).

**Code mapping:**
- Use existing `myrheim_meyer_dimension()` and `benincasa_dowker_action()` from causal_set
- Conformal weight Δ from conformal.py maps to inverse volume scaling
- Ward identity: translation invariance of P(A) under causal automorphisms

## Discriminator Test Design

### Test 1: Manifold causal set (sprinkle_minkowski)
- Expected: H¹ small, Born probabilities match geometric volumes
- Classical limit emerges

### Test 2: Random DAG (random_poset)
- Expected: H¹ large, Born probabilities incoherent
- No classical interpretation possible

### Test 3: Superposition state
- Expected: Non-zero interference terms, H¹ ≠ 0
- Born rule gives correct marginal probabilities
- Third-order interference = 0 (Sorkin condition)

### Test 4: Decoherence
- Start with superposition, grow causal set
- As causal set grows, H¹ → 0
- Interference terms → 0
- Born probabilities → classical volumes
- This IS the classical limit emerging from quantum gravity

## Sorkin's Third-Order Condition

Define:
    I₃(A, B, C) = P(A∪B∪C) - P(A∪B) - P(A∪C) - P(B∪C) + P(A) + P(B) + P(C)

In quantum mechanics: I₃ = 0 (only two-slit interference, no three-slit).
In general probabilistic theories: I₃ ≠ 0 is possible.

**Claim:** Local finiteness of the causal set forces I₃ = 0.

**Proof sketch:** The decoherence functional D is bilinear (rank-2 tensor).
Third-order interference requires a rank-3 contribution to D, which would
need D ∈ Γ(C × C × C, Q⊗³). But the sheaf Q ⊗ Q* is defined over C × C
(pairs of histories), and local finiteness means the product C × C × C
has no additional descent data beyond what C × C provides. The extra
factor is redundant — it collapses via the diagonal.

## What This Proves

If the construction works:
1. The Born rule is **geometric**, not logical — it comes from the causal structure
2. Non-contextuality (Gleason's premise) is forced by the causal set's partial order
3. The classical limit IS decoherence IS the vanishing of H¹
4. Magic Gap (Lambda-401) is a finite-dimensional shadow of the decoherence functional
