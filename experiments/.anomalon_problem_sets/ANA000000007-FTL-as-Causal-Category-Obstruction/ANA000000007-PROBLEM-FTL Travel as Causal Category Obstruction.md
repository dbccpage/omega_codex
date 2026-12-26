---
problem_id: ANA000000007
title: "FTL Travel as Causal Category Obstruction"
status: OPEN
lambda_target: Lambda-065
depends_on:
  - Lambda-060 (causal_set.py — Causal Set Theory)
  - Lambda-056 (homology.py — Homological Tear Detector)
  - Lambda-052 (topos.py — Subobject Classifier)
substrate: Python 3.11+
references:
  - Hawking, "Chronology Protection Conjecture" (1992)
  - Geroch, "Topology in General Relativity" (1967)
  - Alcubierre, "The Warp Drive: Hyper-Fast Travel within GR" (1994)
  - Visser, "Lorentzian Wormholes" (1996)
  - Morris, Thorne, Yurtsever, "Wormholes, Time Machines" (1988)
  - Penrose, "Gravitational Collapse and Spacetime Singularities" (1965)
---

# The Problem: Faster-Than-Light Travel as Causal Category Obstruction

## Prime Directive for Anomalon

> Treat a causal set as a Category where objects are spacetime events and
> morphisms are causal links. An FTL proposal is a set of new morphisms
> between spacelike-separated events. Determine the conditions under which
> the extended category remains a valid partial order (acyclic).

### The Core Question

Given a causal category C (a finite poset viewed as a thin category) and
a proposed set F of "superluminal links" between spacelike-separated events:

1. **When does C ∪ F contain a directed cycle?** (= closed timelike curve = paradox)
2. **What is the topological obstruction?** (= first homology H₁ of the directed graph)
3. **Can any FTL link be "safe"?** (= acyclic extension of the partial order)

## Layers

### Layer 1: Causal Categories and the Light Cone

A causal set (C, ≤) is a locally finite poset. Viewed as a category:
- Objects: spacetime events
- Morphisms: causal links (a → b means a ≤ b, i.e., b is in a's causal future)
- The category is **thin** (at most one morphism between any pair)
- The category is **skeletal** (no isomorphisms except identities)
- The partial order axiom **forbids cycles** (antisymmetry + transitivity)

Two events are **spacelike-separated** if neither precedes the other:
¬(a ≤ b) and ¬(b ≤ a). The light cone of event a separates its causal
future/past from spacelike-separated events.

### Layer 2: FTL as Proposed Morphism Extension

An FTL proposal is a set of ordered pairs F = {(a₁,b₁), ..., (aₖ,bₖ)}
where each (aᵢ,bᵢ) are spacelike-separated in C. Adding these as morphisms
produces an extended directed graph G = (C.events, C.relations ∪ F).

**Key theorem to prove**: For any causal set sprinkled from (1+1)-dimensional
Minkowski spacetime with ≥ 3 events, adding any **bidirectional** FTL link
{(a,b), (b,a)} between spacelike-separated events creates a directed cycle.

### Layer 3: The Homological Obstruction

The directed graph G has a **cycle** iff H₁(G) ≠ 0 when we view G as a
1-dimensional simplicial complex (events = 0-simplices, edges = 1-simplices).

More precisely: compute the first homology of the undirected underlying graph
of the transitive closure. A nonzero H₁ detects a topological loop, and if
that loop is **consistently directed**, it's a closed timelike curve.

The obstruction to FTL is **cohomological**: it lives in H¹(G, Z).

### Layer 4: The Alcubierre Classification

Not all FTL proposals are equal:

1. **Bidirectional FTL** (a↔b): Always creates CTCs in Minkowski (Layer 2 theorem)
2. **Unidirectional FTL** (a→b only): May or may not create CTCs depending on
   the causal structure. Safe iff the extended graph remains a DAG.
3. **Alcubierre-type** (metric deformation): Deforms the causal structure itself
   rather than adding links. Requires negative energy density (violation of
   Null Energy Condition).

### Layer 5: Lambda Connections

- **Lambda-060 (causal_set.py)**: Provides CausalSet, CausalEvent, sprinkle_minkowski,
  minkowski_precedes, causal_category — the foundation for building causal sets
- **Lambda-056 (homology.py)**: Provides Chain, ChainComplex, compute_homology —
  the H₁ computation for detecting cycles
- **Lambda-052 (topos.py)**: SubobjectClassifier Ω classifies "safe" vs "unsafe"
  FTL links via the characteristic function χ: F → Ω

## Falsifiable Predictions

1. **No bidirectional FTL**: For any Minkowski sprinkling with n ≥ 3,
   adding (a,b) and (b,a) for spacelike a,b always creates H₁ ≠ 0.

2. **Some unidirectional FTL is safe**: There exist causal sets where a single
   unidirectional FTL link (a→b) preserves acyclicity (H₁ = 0).

3. **Density threshold**: As the fraction of spacelike pairs with FTL links
   increases, the probability of CTC creation goes to 1.

4. **The chronology protection invariant**: The number of CTCs created by
   an FTL proposal equals the first Betti number β₁ of the extended graph.

5. **Energy obstruction**: Alcubierre-type deformations require negative energy
   proportional to the "warp factor" (ratio of effective speed to c).

## Input

- CausalSet from Lambda-060 (sprinkled Minkowski)
- Set of proposed FTL links (pairs of spacelike-separated events)

## Output

- FTLVerdict: whether the proposal creates CTCs
- H₁ computation via Lambda-056
- Classification (bidirectional/unidirectional/Alcubierre)
- Energy budget for Alcubierre-type proposals
