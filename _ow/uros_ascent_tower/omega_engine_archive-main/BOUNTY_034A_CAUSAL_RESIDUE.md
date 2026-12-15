# BOUNTY 034A: Causal Residue Formalization

**Domain:** Foundational Category Theory, Laws of Form
**Status:** OPEN
**Difficulty:** Hard
**Parent Bounty:** BOUNTY_034 (Emergent Poset Genesis)
**Dependencies:** BOUNTY_032A (Formal Model)
**Lambda Kernels Required:** None (pure mathematics)

## Overview

When multiple distinctions are made in sequence, the *order* of distinctions leaves a "causal residue" — a partial order encoding which cuts preceded which. This bounty formalizes that residue.

## The Problem

**Given:** A sequence of n distinctions (cuts) applied to the Void V.

**Question:** What structure emerges from the sequence itself, independent of the regions created?

**Insight:** The sequence d₁, d₂, ..., dₙ has a natural partial order: dᵢ ≤ dⱼ if dᵢ was made before dⱼ. This is the "causal residue."

## Mathematical Framework

### Definition 1 (Distinction Sequence)

A **distinction sequence** is a finite ordered list:

$$\mathcal{D} = (d_1, d_2, ..., d_n)$$

where each dᵢ is a cut operation applied to the current state.

### Definition 2 (Causal Order)

The **causal order** ≤_c on D is defined by:

$$d_i ≤_c d_j \iff i ≤ j$$

This is a total order (every sequence is totally ordered in time).

### Definition 3 (Causal Residue)

The **causal residue** of D is the poset:

$$\text{Res}(\mathcal{D}) = (\{d_1, ..., d_n\}, ≤_c)$$

This is the "fossil record" of the distinctions.

### Definition 4 (Induced Poset)

The **induced poset** P(D) is constructed by:

1. Objects: all regions created by D
2. Morphisms: inclusion relations (region A is inside region B)

**Claim:** P(D) can be recovered from Res(D) plus the topology of cuts.

## Deliverables

### D1: Explicit Construction

Given Res(D), construct P(D):

```
Res(D) = {d₁ < d₂ < ... < dₙ}
         ↓ (topology of cuts)
P(D) = {regions, inclusions}
```

### D2: Minimality Theorem

Prove that P(D) is the **minimal** poset carrying the information of D:

$$\text{For all posets } Q: \quad P(\mathcal{D}) → Q → \mathbf{Set} \implies P(\mathcal{D}) \cong Q$$

(Any smaller poset loses information.)

### D3: Recovery Theorem

Show that Res(D) can be recovered from P(D) up to isomorphism:

$$\text{Res}(P(\mathcal{D})) \cong \text{Res}(\mathcal{D})$$

The causal order is "encoded" in the poset structure.

## Example: Two Cuts

Starting from V:

1. Cut d₁ creates {0₁, 1₁, ∂₁}
2. Cut d₂ (inside 1₁) creates {0₂, 1₂, ∂₂} within 1₁

**Causal Residue:**
```
d₁ < d₂
```

**Induced Poset P(D):**
```
       ∂₁
      / | \
     0₁ 1₁ (partially refined)
        |
       ∂₂
      / \
    0₂  1₂
```

The nesting structure encodes that d₂ came after d₁.

## Connection to QM (Optional)

In quantum mechanics, the causal order of measurements affects outcomes. The causal residue is analogous to the "measurement history" that determines the current state.

## Success Criteria

1. **Rigorous:** Formal definitions, not metaphors
2. **Constructive:** Explicit algorithms for building P(D) from Res(D)
3. **Invertible:** The residue is recoverable from the poset

## References

- Spencer-Brown, G. (1969). *Laws of Form*, Chapter 2
- Sorkin, R. (1991). "Causal Sets" (posets in quantum gravity)
- BOUNTY_032A (Formal Model) — primordial poset P₁
