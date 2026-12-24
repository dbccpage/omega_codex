# BOUNTY 035A: The Initial Presheaf F₁

**Domain:** Presheaf Theory, Category Theory
**Status:** OPEN
**Difficulty:** Medium
**Parent Bounty:** BOUNTY_035 (Void-to-Presheaf Transition)
**Dependencies:** BOUNTY_032A (Formal Model) — **SOLVED**
**Lambda Kernels Required:** None (pure mathematics)

## Overview

Define the minimal non-trivial presheaf F₁: P₁ᵒᵖ → Set on the primordial poset. This is the "first memory structure" — the minimal apparatus needed to record that a distinction was made.

## The Setup

From BOUNTY_032A, we have the primordial poset P₁:

```
       ∂ (boundary)
      / \
     0   1
  (out) (in)
```

We need to define F₁: P₁ᵒᵖ → Set such that:
1. F₁ is non-trivial (not constant)
2. F₁ is minimal (no unnecessary structure)
3. F₁ "remembers" the distinction

## Mathematical Framework

### Definition 1 (Initial Presheaf)

The **initial presheaf** F₁ on P₁ is defined by:

| Object | F₁(object) | Interpretation |
|--------|-----------|----------------|
| UNMARKED (0) | ∅ | "No content outside the mark" |
| MARKED (1) | {*} | "One content inside the mark" |
| BOUNDARY (∂) | {*, ⊥} | "Two-valued: in or out" |

### Definition 2 (Restriction Maps)

For a presheaf, we need restriction maps for each morphism in P₁ᵒᵖ:

| Morphism (in P₁ᵒᵖ) | F₁ on morphism | Map |
|--------------------|----------------|-----|
| ∂ → 0 (dual of 0 → ∂) | F₁(∂) → F₁(0) | {*, ⊥} → ∅ (unique map) |
| ∂ → 1 (dual of 1 → ∂) | F₁(∂) → F₁(1) | {*, ⊥} → {*} via (* ↦ *, ⊥ ↦ *) |

**Note:** The map to ∅ is forced (unique map to empty set). The map to {*} collapses both boundary values to the single marked value.

### Definition 3 (Alternative: Representable Presheaf)

Consider the representable presheaf y(1) = Hom_P₁(−, 1):

| Object | y(1)(object) | Size |
|--------|-------------|------|
| 0 | Hom(0, 1) = ∅ | 0 |
| 1 | Hom(1, 1) = {id} | 1 |
| ∂ | Hom(∂, 1) = ∅ | 0 |

This is simpler but less informative — it doesn't track the boundary.

### Definition 4 (The Subobject Classifier Ω)

The most canonical choice is the **subobject classifier** Ω on P₁:

Ω(U) = {sieves on U}

For P₁:
- Ω(0) = {∅, {id₀}} ≅ {0, 1} (two sieves)
- Ω(1) = {∅, {id₁}} ≅ {0, 1} (two sieves)
- Ω(∂) = {∅, {id_∂}, {inc₀}, {inc₁}, {inc₀, id_∂}, {inc₁, id_∂}, {inc₀, inc₁}, {inc₀, inc₁, id_∂}} ≅ 2³ values

This is richer but may be "too much" for the initial presheaf.

## Deliverables

### D1: Choose the Right F₁

Compare the candidates:
1. "Content presheaf" (∅, {*}, {*, ⊥})
2. Representable y(1)
3. Representable y(∂)
4. Subobject classifier Ω

Determine which is "initial" in the sense of being the minimal structure that:
- Distinguishes marked from unmarked
- Has non-trivial restriction maps

### D2: Verify Presheaf Laws

For the chosen F₁, verify:
1. **Identity:** F₁(id) = id for all objects
2. **Composition:** F₁(g ∘ f) = F₁(f) ∘ F₁(g) (contravariant)

### D3: Compute Sections

Compute the global sections:

$$\Gamma(P_1, F_1) = \lim_{U \in P_1} F_1(U)$$

This is the "global content" of F₁ — what can be consistently observed from all regions.

### D4: Connect to H¹

Show that F₁ has non-trivial H¹:

$$H^1(P_1; F_1) \neq 0$$

The non-triviality comes from the fact that local sections on {0, 1} cannot extend to a global section.

## Success Criteria

1. **Minimal:** The chosen F₁ is the smallest non-trivial presheaf
2. **Verifiable:** Presheaf laws can be checked algorithmically
3. **Interpretable:** Clear meaning as "memory of distinction"
4. **Connected:** Links to BOUNTY_032B cohomology

## References

- Mac Lane & Moerdijk (1992). *Sheaves in Geometry and Logic*, I.1-2
- BOUNTY_032A (Formal Model) — P₁ definition
- BOUNTY_032B (Cohomological Proof) — H¹ structure
