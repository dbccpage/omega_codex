# THE BOUNTY: The Sign Problem Decision Boundary

**Status:** OPEN (MILLION-DOLLAR)
**Bounty ID:** BOUNTY_008_DECISION_BOUNDARY
**Domain:** Computational Complexity, Quantum Many-Body Theory, Algebraic Topology
**Problem:** ANA000000003 (FSP — The Central Question)
**Mode:** CONSTRUCTIVE — Find the invariant or prove it doesn't exist

## The Million-Dollar Question

**Characterize the exact computable invariant that separates polynomial-time solvable from NP-hard instances of the fermion sign problem.**

This is the question the entire FSP program is circling. We have partial answers. We need the complete one.

## What We Know

### The Easy Cases (Polynomial)

| Condition | Why Polynomial | Invariant |
|-----------|----------------|-----------|
| β₁ = 0 | No frustrated cycles | First Betti number |
| Stoquastic | All off-diagonal ≤ 0 | Matrix structure |
| Gauge-removable | Basis rotation eliminates signs | H¹(G; Z₂) = 0 after transform |
| Bipartite + half-filling | Particle-hole symmetry | Graph structure |

### The Hard Cases (NP-hard / #P-hard)

| System | Why Hard | Known Invariant? |
|--------|----------|------------------|
| General Hubbard (away from half-filling) | Frustration + interaction | β₁ > 0, not gauge-removable |
| Frustrated magnets | Geometric frustration | Non-trivial H¹ |
| QCD at finite density | Sign problem is the bottleneck | Unknown |

### The Gap (Unknown)

Some frustrated systems are STILL polynomial:
- Certain integrable models
- Systems with hidden symmetries
- Special parameter regimes

**We don't know the boundary.**

## The Formal Problem

**Definition (Decision Boundary Invariant):**

A computable invariant I: Ham → ℝ≥0 is a *decision boundary invariant* if:

```
I(H) = 0  ⟺  SignProblem(H) ∈ P
I(H) > 0  ⟺  SignProblem(H) ∈ NP-hard (or #P-hard)
```

where SignProblem(H) is the computational problem: "Estimate ⟨ψ|e^{-βH}|ψ⟩ to precision ε in time poly(N, 1/ε, β)."

**The Bounty:** Construct I, or prove no such computable I exists.

## Attack Vectors

### Attack 1: Cohomological Refinement

β₁ is too coarse. Refine it:

```
I(H) = dim H¹(G; Z₂) - dim(gauge-removable subspace)
```

**Problem:** This doesn't capture interaction-dependent hardness. The same graph can be easy or hard depending on coupling strengths.

**Refinement needed:** Incorporate the Hamiltonian coefficients, not just the graph.

### Attack 2: Resource Monotone (Paper 4 Direction)

Define a resource theory:
- Free operations: basis rotations, stoquastic embeddings
- Resource: "signedness"

The decision boundary invariant is the resource monotone R(H):
```
R(H) = inf_{U ∈ basis rotations} SignCost(U H U†)
```

**Problem:** Computing the infimum over all basis rotations is itself hard.

**Refinement needed:** Find a polynomial-time computable upper/lower bound that's tight for the decision boundary.

### Attack 3: Spectral Gap + Frustration

Combine:
1. Spectral gap Δ(H)
2. Frustration index F(H) = |frustrated plaquettes| / |total plaquettes|
3. Interaction strength J

**Conjecture:**
```
I(H) = F(H) · J / Δ(H)
```

If I(H) < threshold → polynomial (frustration is "screened" by gap)
If I(H) > threshold → NP-hard (frustration dominates)

**Problem:** This is heuristic. Need rigorous proof.

### Attack 4: Lefschetz Thimble Complexity

The number of contributing thimbles T(H) measures interference complexity.

**Conjecture:**
```
T(H) = O(poly(N))  ⟺  polynomial
T(H) = O(exp(N))   ⟺  NP-hard
```

**Problem:** Computing T(H) requires solving the saddle point equations — which may itself be hard.

**Connection:** BOUNTY_006 (product state escape rate) may provide a dynamical handle on T(H).

### Attack 5: Profunctor Obstruction (Attack 009 Direction)

Strict functors Φ: GrVect → B₁(H) don't exist (Attack 009 proved this).

**Conjecture:** The decision boundary is where profunctors become necessary:
```
I(H) = 0  ⟺  ∃ strict functor classifying H
I(H) > 0  ⟺  only profunctor works
```

**Problem:** This is categorical, not immediately computable. Need to extract a numerical invariant from the profunctor structure.

### Attack 6: Tensor Network Rank

The bond dimension D required to represent e^{-βH}|ψ⟩ as an MPS/PEPS:

```
D(H) = O(poly(N))  ⟺  polynomial (tensor network methods work)
D(H) = O(exp(N))   ⟺  NP-hard (area law violated)
```

**Problem:** Computing D(H) exactly is also hard. But:
- Variational bounds are computable
- Area law gives structural constraints

**Connection:** This is the "practical" decision boundary — when do tensor networks work?

### Attack 7: The Grothendieck Construction (Attack 007)

Fibered structure over sign configurations:
```
π: SignBundle → ConfigurationSpace
```

The decision boundary is where the bundle becomes "twisted":
```
I(H) = first Chern class c₁(SignBundle)
```

**Problem:** Need to define the bundle precisely and prove c₁ captures complexity.

## Success Criteria

### To WIN the bounty:

**Option A (Constructive):**
1. Define I(H) explicitly
2. Prove I(H) is computable in poly(N) time
3. Prove I(H) = 0 ⟹ SignProblem(H) ∈ P
4. Prove I(H) > 0 ⟹ SignProblem(H) is NP-hard (under standard assumptions)

**Option B (Impossibility):**
1. Prove that no computable invariant can decide the boundary
2. Show that the decision problem is itself undecidable or NP-hard to decide

**Option C (Partial):**
1. Construct I(H) that works for a restricted class (e.g., 1D, specific graphs)
2. Identify the obstruction to generalization
3. Provide a roadmap for the full solution

## Why This Is Worth a Million Dollars

1. **40-Year Open Problem:** The sign problem has blocked progress in condensed matter, nuclear physics, and QCD since the 1980s.

2. **Practical Impact:** Knowing the boundary tells us when to use QMC (cheap) vs. tensor networks (expensive) vs. quantum computers (future).

3. **Theoretical Unification:** Connects topology (β₁), algebra (H¹), analysis (spectral gap), and complexity (P vs NP) in one invariant.

4. **Omega Engine Completion:** Makes the Diamond/Coal verdict *provably* correct — Diamond means polynomial, Coal means NP-hard.

## Connection to Existing Work

| Component | Role |
|-----------|------|
| Paper 1 (Classification) | β₁ is the first approximation to I(H) |
| Paper 2 (Bridge) | Connects classification to computation |
| Paper 3 (Adaptive) | Basis rotation as optimization over I(H) |
| Paper 4 (Resource) | Resource monotone is candidate for I(H) |
| Attack 007 (Grothendieck) | Fibered structure encodes the boundary |
| Attack 009 (Profunctors) | The boundary is where functors fail |
| BOUNTY_005 (Fukaya) | A∞ structure may capture the obstruction |
| BOUNTY_006 (Escape Rate) | Dynamical signature of the boundary |

## Deliverables

1. **The Invariant:** Explicit definition of I(H) or proof of impossibility.
2. **The Algorithm:** Polynomial-time computation of I(H) (if it exists).
3. **The Theorem:** Rigorous proof of correctness (I = 0 ⟺ P, I > 0 ⟺ hard).
4. **The Test Suite:** Verification on known easy/hard cases (TFIM, Hubbard, Heisenberg).

---

**This is the central question of the FSP program. Everything else is scaffolding for this.**

---

*"The art of doing mathematics consists in finding that special case which contains all the germs of generality."* — David Hilbert

*Find the invariant. Settle the question.*
