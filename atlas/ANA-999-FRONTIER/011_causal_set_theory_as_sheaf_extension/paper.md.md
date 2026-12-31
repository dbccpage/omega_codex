---
title: "Problem 000000001: Causal Set Theory as Sheaf Extension"
subtitle: "A Structural Proof of Reality via Category Theory"
date: 2026-02-16
status: Corrected (2026-12-27) — central claims refuted and repaired; see §0
lambda_id: Lambda-060
location: anomalon_kernel/domain/invariants/catkit/causal_set.py
tests: tests/test_causal_set.py (51 passed)
references:
  - Bombelli, Lee, Meyer, Sorkin, "Spacetime as a Causal Set" (1987)
  - Sorkin, "Causal Sets: Discrete Gravity" (2003)
  - Myrheim, "Statistical Geometry" (1978)
  - Meyer, "The Dimension of Causal Sets" (1988)
  - Benincasa, Dowker, "The Action for Causal Sets" (2010)
  - Brightwell, Gregory, "Structure of Random Discrete Spacetime" (1991)
  - Mac Lane, Moerdijk, "Sheaves in Geometry and Logic" (1994)
  - Mac Lane, "Categories for the Working Mathematician" (1978)
  - Riehl, "Category Theory in Context" (2016)
  - Loregian, "Coend Calculus" (2021)
---

# Problem 000000001: Solution

## 0. Repair Note (2026-12-27) — Read First

A forensic audit of this solution (problem statement, Python prototype, and
Rust port) found seven structural, algebraic, and categorical flaws that break
the solution as originally written. Each flaw was refuted in core Lean 4 and
repaired. The original text is preserved below; every corrected passage is
marked **[Corrected 2026-12-27]**. The full claim-by-claim verdict table,
evidence classes, and receipts are in
`ANA000000001-REPAIR-NOTE-2026-12-27.md`; the Lean refutations and repairs are
in `ANA000000001-LEAN-CausalSheafRepair.lean` (Lean 4.35.0, core only, no
`sorry`); the exact estimator checks are in
`ANA000000001-PYTHON-MomentCheck.py`.

Summary of what fell and what replaces it:

1. **Site collapse.** Intervals are not objects of `Caus(C)`, `Int(C)` has no
   pullbacks (the intersection of two causal diamonds need not be an
   interval), and the pointwise cover of §2.3 collapses any sheaf on it to a
   product of singleton values. Replaced by the meet-semilattice `Conv(C)` of
   order-convex subsets with link-preserving causal covers.
2. **Vacuous sheaf test.** `F(I) = (V, d, κ, L)` is a single computed tuple —
   a subsingleton presheaf, whose sheaf condition holds vacuously (this is
   why noise passed "Sheaf consistent: Yes (vacuously)" in §7.2). Replaced by
   three typed constructions: extensive valuations (volume, BD action with
   boundary-gluing defect), the tropical lax functor (chain length), and a
   non-trivial presheaf of faithful local embeddings with intensive Čech
   fields (curvature density `R̂ = S_BD / V`).
3. **Wrong estimator algebra.** The 2D and 4D Benincasa–Dowker coefficients
   of §3.2 fail every flat-space moment cancellation; the Myrheim–Meyer
   formula of §3.1 has a factor-of-2 error; the chain-volume dimension drops
   the Brightwell–Gregory prefactor `c_d`, which alone predicts
   `d̂ ≈ 1.454` at `n = 40, d = 2` — a suppression larger than the whole
   effect §9.1 attributed mainly to boundary effects. All corrected in §3.
4. **Kan sandwich collapse.** `Ran_K F − Lan_K F` evaluated at objects of the
   base category is identically zero (hence 0.0 for both manifold and noise
   in §7.2) and inverts for non-monotone estimators. Replaced by evaluation
   on a strict coarse-graining at unobserved objects, for monotone
   observables only (§5.3).
5. **Impossible adjunction.** No deterministic adjunction `|·| ⊣ S_ρ` exists
   (finite-vs-infinite Hom-set pigeonhole), `|C| = Lan_K(F)` is a type error,
   and "manifold-like ⟺ η_C iso ⟺ descent" is false as stated. Replaced by a
   stochastic sprinkling channel (Markov kernel / Giry monad) plus a
   chart-descent certificate on `Conv(C)` whose obstruction is the
   non-abelian Čech cocycle `ω_ijk` (§5).
6. **"Structural proof of reality" — downgraded.** What the repaired
   structure establishes is a statistical-cohomological *characterization
   problem* with checkable local conditions, not a proof of reality. §10 is
   corrected accordingly.

## 1. Problem Statement

**Input:** The categories of Manifolds, Hilbert Spaces, and Groups.

**Operations:** Functors, Natural Transformations, Limits/Colimits, Cohomology.

**Output:** A structural proof of reality.

Specifically:

> Treat a causal set as a Category where objects are events and morphisms
> are causal links (event A precedes event B). Define a Sheaf over this
> causal category that assigns geometric data (like volume or curvature)
> to each interval. Determine the conditions under which this sheaf can
> be "extended" to a smooth manifold (a concept called "sprinkling").

**Goal:** Find the universal property that determines which discrete posets
are "manifold-like" and which are just random noise.

---

## 2. Mathematical Framework

### 2.1 Causal Set Theory (Background)

Causal set theory (Bombelli, Lee, Meyer, Sorkin 1987) proposes that spacetime
at the Planck scale is not a smooth manifold but a locally finite partially
ordered set (poset). The fundamental hypothesis:

> **The Hauptvermutung:** A causal set that faithfully embeds into a
> Lorentzian manifold determines that manifold up to isometry (in the
> large-density limit).

A **causal set** is a pair (C, ≼) where:

- C is a set of elements (spacetime events)
- ≼ is a partial order (reflexive, antisymmetric, transitive)
- **Local finiteness:** For all x ≼ y, the set {z : x ≼ z ≼ y} is finite

The partial order encodes the causal structure: x ≼ y means "event x can
causally influence event y."

### 2.2 The Causal Category

**Definition.** Given a causal set (C, ≼), define the category **Caus(C):**

| Component | Definition |
|-----------|------------|
| Objects | Elements of C (spacetime events) |
| Morphisms | For each pair x ≼ y, a unique morphism x → y |
| Composition | Transitivity: x → y and y → z compose to x → z |
| Identity | Reflexivity: id_x : x → x for all x |

This is a **thin category** (at most one morphism between any pair of objects),
which is the standard categorical presentation of a poset. It is equivalently
a category enriched over the poset ({0, 1}, ≤).

**Causal intervals.** For x ≼ y, the Alexandrov interval is:

```
I(x, y) = {z ∈ C : x ≼ z ≼ y}
```

This is a full subcategory of Caus(C). Intervals serve as the "open sets"
of the causal topology.

### 2.3 The Grothendieck Topology

To define sheaves on Caus(C), we equip it with a Grothendieck topology.

**Definition (Interval Site).** The interval topology J on Caus(C) is the
Grothendieck topology where a covering family of an interval I(x, y) is a
finite collection of sub-intervals {I(x_i, y_i)} such that every element
of I(x, y) belongs to at least one I(x_i, y_i).

There is an alternative choice (the Alexandrov topology, where upward-closed
sets are opens), but the interval topology is the correct one for the
sprinkling problem because it captures the physical notion that geometric
data should be locally determined by causal diamonds.

**[Corrected 2026-12-27]** The interval site as defined here does not work,
for three independent reasons (Lean: `mink6_inter_not_interval`,
`pointwise_sheaf_erases_causal_order`):

- Intervals `I(x, y)` are not objects of `Caus(C)` (whose objects are
  events); they are objects of the twisted arrow category, and `F(I(x, y))`
  is a *section value*, not a stalk.
- `Int(C)` does not have pullbacks: in flat 1+1D Minkowski space the
  intersection `I(a₁, b₁) ∩ I(a₂, b₂)` of two causal diamonds is in general
  not an interval (concretely `{m₁, m₂}` for the six-event configuration in
  the Lean file), so Čech overlap products over `Int(C)` are ill-typed.
- The cover definition above — any family whose *element union* is `I(x, y)`
  — admits the singleton cover `{I(z, z) : z ∈ I(x, y)}`, forcing
  `F(I(x, y)) ≅ ∏_{z ∈ I(x, y)} F(I(z, z))` for any sheaf on this site: all
  causal relations inside the interval are erased.

**Replacement.** The site is the meet-semilattice `Conv(C)` of order-convex
subsets of `C` (closed under binary intersection, so pullbacks exist;
intervals are convex, and convexity is preserved under intersection — Lean:
`interval_convex`, `inter_convex`). Covers are **causal covers**: families
of convex subsets covering `U` such that every Hasse link `x ≺ y` inside `U`
is contained in a single member. Singleton covers are thereby rejected on
any non-trivial link (Lean: `singleton_cover_rejected_on_chain2`).

### 2.4 The Geometric Sheaf

**Definition.** The Geometric Sheaf is a presheaf:

```
F : Caus(C)^op → GrVect
```

assigning to each interval I(x, y) a tuple of geometric data.

**The stalk at an interval I(x, y):**

```
F(I(x, y)) = (V, d, κ, L)
```

**[Corrected 2026-12-27]** Two errors. First, `F(I(x, y))` is not a stalk:
the stalk at an event `x` would be `F_x = colim_{x ∈ I} F(I)`; `F(I)` is a
section value over `I`. Second — and fatal to §6.2/§7.2 as a test — assigning
*one computed tuple* per interval makes every fiber a subsingleton, and every
subsingleton presheaf satisfies separation and gluing **vacuously** on every
poset (Lean: `subsingleton_presheaf_vacuously_sheaf`). The four components
also obey incompatible algebraic laws and cannot live in one presheaf:

- `V(U) = |U|` is an *extensive valuation* (inclusion–exclusion; Lean:
  `card_valuation`). The BD action is extensive plus non-local boundary
  terms, governed by its boundary-gluing defect
  `δS(U, V) = S(U ∪ V) + S(U ∩ V) − S(U) − S(V)`.
- `L(x, y)` is *tropical superadditive* (`L(x,y) + L(y,z) ≤ L(x,z)`; Lean:
  `chain_reverse_triangle`) — a lax (max, +)-functor, not a presheaf.
- Dimension and curvature must be treated as *intensive* fields: the
  curvature observable is the density `R̂(U) = S_BD(U) / |U|`, compared
  across overlaps by the Čech coboundary `δ⁰R̂` (Lean: `cech_d1_d0_zero`),
  not by raw variance of `S_BD` — which penalizes curved manifolds, since
  `S_BD(U) ≈ ∫_U R dV` scales with volume.

The non-trivial replacement for `F` is the presheaf of **faithful local
embeddings** of convex subsets into a target Lorentzian causal model
(Lean: `embedPresheaf`), whose sections are genuine data, not computed
tuples.

| Component | Symbol | Definition | Continuum Limit |
|-----------|--------|------------|-----------------|
| Volume | V | \|I(x,y)\| (cardinality) | Spacetime volume Vol(J⁺(x) ∩ J⁻(y)) |
| Dimension | d | Chain-volume / Myrheim-Meyer estimator | Manifold dimension |
| Curvature | κ | Benincasa-Dowker action | Scalar curvature R |
| Chain length | L | Longest chain from x to y | Geodesic distance |

**Restriction maps.** For sub-intervals I(x', y') ⊆ I(x, y):

```
ρ_{I(x,y), I(x',y')} : F(I(x, y)) → F(I(x', y'))
```

The restriction re-computes all geometric data on the sub-interval.

**The sheaf condition.** F is a sheaf (not just a presheaf) if:

1. **(Separated):** Two global geometric assignments that agree on all
   sub-intervals are identical.
2. **(Gluing):** Local geometric data on overlapping sub-intervals that
   agrees on overlaps uniquely extends to a global assignment.

---

## 3. Geometric Estimators

### 3.1 Dimension Estimation

We implemented a hybrid estimator combining two methods.

**Method 1: Chain-Volume Dimension (Primary)**

In d-dimensional Minkowski space, the longest chain L in a causal diamond
containing n sprinkled points scales as:

```
L ~ c_d · n^{1/d}
```

Inverting:

```
d ≈ log(n) / log(L)
```

This is the Hausdorff-dimension approach (Brightwell & Gregory 1991). It is
more robust for finite-size intervals where boundary effects distort the
ordering fraction.

**[Corrected 2026-12-27]** Dropping the prefactor `c_d` is not a harmless
simplification: it biases the estimator by a factor
`d̂ ≈ d / (1 + d·log c_d / log n)`. At `d = 2, c₂ = 2, n = 40` this predicts
`d̂ ≈ log 40 / log(2√40) ≈ 1.454` — most of the suppression to `≈ 1.53`
observed in §7.2 (see §9.1, corrected). The bias is still ≈ 0.18 at
`n = 10⁶`. Corrected estimators: invert `L = c_d · n^{1/d}` jointly using
the Brightwell–Gregory constants, or use slope regression
`d̂⁻¹ = Cov(log|I|, log L(I)) / Var(log|I|)` across nested scales, in which
`log c_d` cancels identically.

**Method 2: Myrheim-Meyer Ordering Fraction (Secondary)**

For a d-dimensional Minkowski causal diamond, the fraction of causally
related pairs among n sprinkled points is:

```
f_d = Γ(d+1) · Γ(d/2) / (2 · Γ(3d/2))
```

| d | f_d |
|---|-----|
| 1 | 1.0000 |
| 2 | 0.5000 |
| 3 | 0.2286 |
| 4 | 0.1000 |

Inverting this relation via binary search gives d from the observed fraction.

**[Corrected 2026-12-27]** The formula as originally printed had denominator
`4 · Γ(3d/2)` — a factor-of-2 error (the ordering fraction is
`R / C(n, 2)` over unordered pairs; the factor is 2, not 4). The original
table (0.5000, 0.2500, 0.1143, 0.0500) is exactly half the true values.
Recomputed exactly: see `ANA000000001-PYTHON-MomentCheck.py`. For `d = 1`
the fraction is 1, not 1/2 (Lean: `mm_1d_chain_is_one`).

**Caveat (discovered during implementation):** The MM ordering fraction is
defined for infinite causal diamonds. For finite rectangular boxes in 1+1D,
the observed fraction is much higher (~0.6-0.8) because the lightcone in
1+1 dimensions subtends most of the spatial extent. The chain-volume
estimator is therefore used as the primary method, with MM as fallback.
Note the corrected `f₂ = 0.5` closes much of the gap this caveat was
written to explain; the remainder is the box-vs-diamond geometry.

### 3.2 Curvature Estimation: The Benincasa-Dowker Action

The BD action (Benincasa & Dowker 2010) is a discrete approximation to
the Einstein-Hilbert action:

```
S_BD = Σ_x Σ_k c_k · n_k(x)
```

where n_k(x) counts the number of k-element inclusive order intervals
with x as the minimum element, and c_k are dimension-dependent coefficients.

**For 2D [Corrected 2026-12-27]:**
`S⁽²⁾ = 2·(N − 2N₁ + 4N₂ − 2N₃)`, layer weights `a = (−2, 4, −2)`.

**For 4D [Corrected 2026-12-27]:**
`S⁽⁴⁾ = (4/√6)·(N − N₁ + 9N₂ − 16N₃ + 8N₄)`, layer weights
`a = (−1, 9, −16, 8)`.

The coefficients originally printed here — 2D `c = (2, −2, 1)` and 4D
`c = (4/3, −8, 16, −64/3, 32/3)` — are **wrong**. Flat-space cancellation
requires the layer weights to annihilate the Poisson–gamma moments
`Σ_k a_k (α)_k / k! = 0` for `α ∈ {1, 2}` (2D) and
`α ∈ {1/2, 1, 3/2}` (4D). The original 2D weights have layer sum
`−2 + 1 = −1 ≠ 0` (full sum `2 − 2 + 1 = 1 ≠ 0`), and the original 4D
layer weights `(−8, 16, −64/3, 32/3)` give moments
`(−14/3, −8/3, −2/3)` — all three fail. The corrected weights annihilate
every required moment. Exact verification (rational arithmetic):
`ANA000000001-PYTHON-MomentCheck.py`; kernel-checked cleared-denominator
identities: Lean `bd2_true_m0`, `bd2_true_m1`, `bd4_true_mhalf`,
`bd4_true_m1`, `bd4_true_m3half`, and the doc-side failures
`bd2_doc_layers_fail`, `bd4_doc_fails_half`, `bd4_doc_fails_one`,
`bd4_doc_fails_3half`. Every numerical result in §7 that used the original
coefficients (curvature means and variances, the §7.3 discriminator) is
therefore **invalid as computed** and must be recomputed with the corrected
stencils before use.

**Key property:** For flat Minkowski space, S_BD → 0 as the density
increases. Deviations from zero indicate curvature. **[Corrected
2026-12-27]** The variance of the raw `S_BD` across sub-intervals does
**not** measure curvature coherence: `S_BD(U) ≈ ∫_U R dV` is extensive, so
its variance across intervals of different volumes conflates volume spread
with curvature failure and penalizes curved manifolds. The corrected
observable is the intensive curvature density `R̂(U) = S_BD(U) / |U|`,
compared across a causal cover by its Čech coboundary norm `‖δ⁰R̂‖`.

---

## 4. The Sprinkling Functor

### 4.1 Definition

Given a d-dimensional Lorentzian manifold (M, g), the sprinkling at
density ρ produces a causal set S_ρ(M) by:

1. Sample n points from M according to a Poisson process with density ρ
2. Inherit the causal order: x ≼ y iff y ∈ J⁺(x) (the causal future of x)

### 4.2 Implementation

We implemented sprinkling for d-dimensional Minkowski space:

```python
sprinkle_minkowski(n_points, dimension, box_size, seed)
```

Points are uniformly distributed in [0, box_size] × [-box_size/2, box_size/2]^{d-1}.
The causal order uses the Minkowski metric:

```
x ≼ y  ⟺  (y⁰ - x⁰)² - Σᵢ (yⁱ - xⁱ)² ≥ 0  and  y⁰ ≥ x⁰
```

Transitive closure is computed after direct relations are established.

### 4.3 The Noise Control

For comparison, we implemented a random DAG generator:

```python
random_poset(n_points, edge_probability, seed)
```

This produces a poset with NO geometric origin. For i < j, an edge
i → j is added independently with probability p. The transitive closure
is computed. This is the negative control for the manifold-likeness test.

**[Corrected 2026-12-27]** This is a weak negative control: the transitive
closure of a dense `G(n, 0.3)` DAG is a near-total order (`L = Θ(n)`,
`d ≈ 1.35` — cf. §7.3), i.e. it tests against an almost-1-dimensional
poset, not against generic non-manifold posets. The dominant class of
random finite posets is the Kleitman–Rothschild 3-layer class, whose
strict chain length is ≤ 2 edges at every cardinality (Lean:
`kr_strict_chain_le_two`) and which violates Lorentzian scaling
`L ~ c_d n^{1/d}` for every finite `d`. KR posets (and homogeneous
non-manifold posets such as `ℤ²` grids) are the benchmark controls the
repaired test must also reject; uniform-statistic checks alone do not
exclude them.

---

## 5. The Universal Property

### 5.1 The Nerve-Realization Adjunction

The universal property that characterizes manifold-like posets is an
adjunction between the category of causal sets and the category of
Lorentzian manifolds.

**Definition.** Consider:

- **Caus:** The category of locally finite posets with order-preserving maps
- **Lor_d:** The category of d-dimensional globally hyperbolic Lorentzian
  manifolds with causal maps

There exist two functors:

**The Sprinkling Functor (Right Adjoint):**

```
S_ρ : Lor_d → Caus
```

Maps a manifold (M, g) to its Poisson sprinkling at density ρ.

**The Geometric Realization Functor (Left Adjoint):**

```
|·| : Caus → Lor_d
```

Maps a causal set C to the "best-fit" Lorentzian manifold, constructed
via the Left Kan Extension of the geometric sheaf F along the inclusion
functor K : Caus(C) → Lor_d.

```
|C| = Lan_K(F)
```

**[Corrected 2026-12-27]** This is a type error: `Lan_K(F)` for
`F : Caus(C)^op → GrVect` is a functor `Lor_d → GrVect`, not a manifold in
`Lor_d` (and the variance of `F` clashes with `K : Caus(C) → Lor_d`). There
is no realization functor defined by this formula.

**The Adjunction:**

```
|·| ⊣ S_ρ
```

**The unit** η_C : C → S_ρ(|C|) asks: "If I realize the best manifold
from C, then re-sprinkle it, do I recover something equivalent to C?"

**The counit** ε_M : |S_ρ(M)| → M asks: "If I sprinkle a manifold and
then realize, do I recover the manifold?"

### 5.2 The Theorem

**A locally finite poset C is manifold-like if and only if the unit η_C
is an isomorphism (up to coarse-graining).**

Equivalently, in terms of the geometric sheaf:

**C is manifold-like if and only if the sheaf F on Caus(C) satisfies
descent** — i.e., the canonical map

```
F(I) → lim_{J covers I} F(J)
```

is an isomorphism for all sufficiently large intervals I.

**[Corrected 2026-12-27] — §5.1–§5.2 are refuted as stated and replaced.**

1. **No deterministic adjunction `|·| ⊣ S_ρ` exists.** An adjunction would
   require a bijection
   `Hom_Lor(|C|, M) ≅ Hom_Caus(C, S_ρ(M))`. For finite `C` and a finite
   sprinkling `S_ρ(M)` of size `k`, the right side is finite (at most `k`
   maps out of a 1-element `C`), while for any non-empty manifold `M`
   (`d ≥ 1`) the left side is infinite. No bijection exists (Lean:
   `pigeonhole`, `no_deterministic_adjunction_finite_sprinkling`; the
   pigeonhole proof uses `Classical.em`, so that one theorem's axiom audit
   includes `Classical.choice` — see the repair note). This is independent
   of the stochasticity of sprinkling, which already prevents `S_ρ` from
   being a deterministic functor `Lor_d → Caus`. (§8 of the original text
   already flagged the adjunction as conjectural/stochastic; §5.2 and §10
   nevertheless asserted it as a theorem. The assertion is withdrawn.)
2. **The η_C-isomorphism criterion is false for genuine sprinklings.** Two
   independent sprinklings of the same manifold are almost surely
   non-isomorphic as posets, so strict isomorphism of `η_C` fails exactly
   where manifold-likeness holds.
3. **Replacement (two layers).**
   - *Stochastic layer.* Sprinkling at density `ρ` is a Markov kernel
     `P_ρ : Lor_d → 𝒢(Caus)` — a morphism in **Stoch** via the Giry monad
     `𝒢` — not a functor into `Caus`, and it has no deterministic left
     adjoint.
   - *Descent layer.* Manifold-likeness is a **witnessed chart-descent
     problem** on the `Conv(C)` site of §2.3 (corrected): fix local model
     balls `B_r ⊂ ℝ^{1,d−1}` and symmetry group `G = Iso(ℝ^{1,d−1})`. A
     causal cover `{U_i}` admits a descent certificate at tolerance `ε`
     if each `U_i` carries a faithful local embedding `φ_i` with Poisson
     volume fidelity `|ρ·Vol(φ_i(W)) − |W| ≤ ε|W|` on convex `W ⊆ U_i`;
     on overlaps the embeddings agree up to transition isometries
     `g_ij ∈ G`; and on triple overlaps the non-abelian Čech obstruction
     `ω_ijk := g_ij · g_jk · g_ik⁻¹` lies in `B_ε(1_G)`. The certificate
     structure and the exact-transition vanishing theorem are formalized
     (Lean: `ChartDescentCert`, `cocycleObstruction`,
     `global_embedding_vanishing_cocycle`). Whether vanishing of `ω` plus
     the scaling tests of §3 (corrected) *characterizes* manifold-likeness
     is a **conjecture**, stated as such — not a theorem, and not an
     equivalence with any adjunction unit.

### 5.3 The Kan Extension Sandwich

Using the KanExtensionPair from Lambda-051, for each interval:

```
Lan_K(F)(I)  ≤  True_Geometry(I)  ≤  Ran_K(F)(I)
```

- **Left Kan** (optimistic): best-case geometric interpretation
- **Right Kan** (pessimistic): worst-case geometric interpretation
- **Confidence width** Ran − Lan: measures how well-determined the geometry is

For manifold-like posets, the sandwich width → 0 as density → ∞.
For random noise, the sandwich width remains O(1).

**[Corrected 2026-12-27]** As used in §7.2 this test is void. For any
order-reflecting inclusion `K` and monotone `F`,
`Lan_K F(K(a)) = F(a) = Ran_K F(K(a))` identically on the image of `K`
(Lean: `kan_sandwich_collapses_on_image`): evaluated at objects already in
the base category, the width is **guaranteed 0.0 for manifold and noise
alike** — which is exactly what §7.2 reports. Worse, empirical dimension
and curvature estimators are not monotone under inclusion, and for
non-monotone `F` the sandwich *inverts* (`Ran_K F(b) < Lan_K F(b)`; Lean:
`kan_sandwich_inverts_when_nonmonotone`). The corrected use: evaluate the
Kan envelopes on a **strict coarse-graining** `K : A ↪ B` at **unobserved**
objects `b ∉ im(K)`, applied to **monotone** observables (volume, chain
length, or monotone envelopes of the estimators), where
`Lan ≤ G ≤ Ran` is a theorem (Lean:
`kan_sandwich_valid_for_monotone_extension`).

---

## 6. Implementation

### 6.1 Module: `causal_set.py` (Lambda-060)

**Location:** `anomalon_kernel/domain/invariants/catkit/causal_set.py`

**Dependencies (all internal to catkit):**

| Primitive | Source | Lambda |
|-----------|--------|--------|
| `FiniteCategory`, `Morphism` | `coend_calculus.py` | — |
| `Presheaf`, `SheafCondition`, `Restriction` | `sheaf.py` | Lambda-052 |
| `kan_pair`, `KanExtensionPair` | `kan.py` | Lambda-051 |
| `Score` | `latch.py` | — |

No external packages. Pure Python 3.11+.

**Exported API:**

| Function/Class | Purpose |
|----------------|---------|
| `CausalEvent` | Spacetime event with label and coordinates |
| `CausalSet` | Locally finite poset with interval/chain operations |
| `causal_category(cs)` | Convert CausalSet to FiniteCategory (thin category) |
| `GeometricData` | Stalk of the geometric sheaf (V, d, κ, L) |
| `myrheim_meyer_dimension(cs, a, b)` | Hybrid dimension estimator |
| `benincasa_dowker_action(cs, a, b)` | Discrete curvature action |
| `build_geometric_sheaf(cs)` | Construct the Presheaf with restriction maps |
| `sprinkle_minkowski(n, dim, box, seed)` | Poisson sprinkling (manifold signal) |
| `random_poset(n, p, seed)` | Random DAG (noise control) |
| `manifold_likeness_test(cs)` | Full 4-condition manifold-likeness test |
| `ManifoldLikenessVerdict` | Result dataclass with diagnostics |

### 6.2 The Manifold-Likeness Test

The `manifold_likeness_test` combines four checks:

**Step 1: Build the Geometric Sheaf**

Compute GeometricData for up to 200 intervals (capped for performance).
Each interval gets dimension, curvature, volume, and chain length.

**Step 2: Sheaf Descent (Lambda-052)**

Use `SheafCondition.verify_gluing()` to check whether local sections
agree on overlaps. Tears indicate non-manifold structure.

**[Corrected 2026-12-27]** With `F(I)` a single computed tuple, this step
checks a subsingleton presheaf and passes vacuously (§2.4, corrected). It
carries no discriminating information in either implementation and must
not be counted as evidence; the repaired test replaces it with the
chart-descent certificate of §5.2 (corrected).

**Step 3: Dimensional Coherence**

Compute the mean and variance of the dimension estimates across all
intervals. A manifold has low variance (all intervals estimate the
same dimension). Noise may have high or low variance depending on
structure.

**Step 4: Curvature Coherence**

Compute the mean and variance of the Benincasa-Dowker action across
intervals. This is the primary discriminator:

- **Manifold:** Low curvature variance (flat Minkowski → self-consistent BD action)
- **Noise:** High curvature variance (random structure → incoherent BD action)

**Step 5: Kan Sandwich Width (Lambda-051)**

Compute Left and Right Kan extensions on a 15-event subsample. The
confidence width measures how well-determined the geometry is.

**[Corrected 2026-12-27]** Void as implemented, twice over: the width is
evaluated on the image of `K`, where it is identically zero (§5.3,
corrected), and the estimators fed to it are non-monotone, where the
sandwich can invert. The Rust port does not compute Kan extensions at all
at this step (see the RUST-PORT repair note).

**Step 6: Verdict**

```
is_manifold_like = sheaf_consistent AND dim_coherent AND curv_coherent
confidence = min(tear_score, dim_score, curv_score, sandwich_score)
```

---

## 7. Empirical Results

### 7.1 Test Suite

51 tests in `tests/test_causal_set.py`, organized as:

| Test Class | Count | Tests |
|------------|-------|-------|
| `TestCausalSetPrimitives` | 12 | Interval, chain, relation, precedence |
| `TestCausalCategory` | 6 | Objects, morphisms, Hom-sets, composition |
| `TestMinkowskiCausality` | 5 | Timelike, lightlike, spacelike, past |
| `TestSprinkling` | 5 | Size, determinism, relations, acyclicity, ordering |
| `TestRandomPoset` | 3 | Size, no-coords, acyclicity |
| `TestMyrheimMeyer` | 3 | 2D dimension, total order, small interval |
| `TestBenincasaDowker` | 2 | Flat space, small interval |
| `TestGeometricSheaf` | 4 | Sections, volume, restrictions, noise |
| `TestManifoldLikeness` | 5 | Manifold pass, noise fail, discrimination, JSONL, graceful |
| `TestKanSandwich` | 2 | Bounded, nonnegative |
| `TestGeometricData` | 4 | Equality, approximation, inequality |

All 51 tests pass in ~5 seconds.

### 7.2 Discrimination Results

**Manifold (2D Minkowski, n=40, seed=137):**

| Metric | Value |
|--------|-------|
| Sheaf consistent | Yes |
| Dimension mean | ~1.53 |
| Dimension variance | ~0.06 |
| Curvature mean | ~2.3 |
| Curvature variance | ~12.3 |
| Kan sandwich width | 0.0 |
| **Verdict** | **MANIFOLD-LIKE** |
| **Confidence** | **0.88** |

**Noise (Random DAG, n=40, p=0.3, seed=137):**

| Metric | Value |
|--------|-------|
| Sheaf consistent | Yes (vacuously) |
| Dimension mean | ~1.35 |
| Dimension variance | ~0.003 |
| Curvature mean | ~15.6 |
| Curvature variance | ~474.7 |
| Kan sandwich width | 0.0 |
| **Verdict** | **NOT MANIFOLD-LIKE** |
| **Confidence** | **0.00** |

**[Corrected 2026-12-27] — reading the §7.2 tables.** (i) "Sheaf
consistent: Yes" for both rows is the vacuous subsingleton pass (§2.4).
(ii) "Kan sandwich width 0.0" for both rows is the image-collapse identity
(§5.3), not evidence about either poset. (iii) The manifold dimension mean
≈ 1.53 sits next to the prefactor-only prediction 1.454 (§3.1, §9.1
corrected). (iv) Both curvature rows were computed with the refuted §3.2
coefficients and are invalid as numbers. The verdicts may be directionally
right, but of the six metrics tabulated, only dimension mean/variance
survive audit, and they do not by themselves separate the KR class (§4.3,
corrected).

### 7.3 The Discriminator

The primary discriminator is **curvature variance** (Benincasa-Dowker
action coherence):

```
Manifold curvature variance:  12.3    (coherent — flat space is self-consistent)
Noise curvature variance:    474.7    (incoherent — random structure has no geometry)
```

This is the sheaf condition made concrete. In a manifold, the BD action
on sub-intervals gives consistent values because the underlying geometry
is smooth. In noise, the BD action fluctuates wildly because there IS no
underlying geometry — the sections do not glue.

**[Corrected 2026-12-27]** This paragraph is withdrawn. The tabulated
variance gap was computed with the refuted §3.2 coefficients, and raw
`S_BD` variance across unequal-volume intervals is not a gluing measure in
any case (§3.2, corrected): an extensive observable fluctuates with volume
even in a perfectly smooth curved geometry. The corrected discriminator
is the Čech coboundary norm `‖δ⁰R̂‖` of the intensive density
`R̂ = S_BD / |U|` over a causal cover of `Conv(C)`, together with the
prefactor-corrected scaling tests of §3 and the cocycle obstruction of
§5.2. Recomputed values under the corrected coefficients are **owed**;
none are claimed here.

The dimension estimator shows a secondary signal:

- Manifold: d ≈ 1.53 (suppressed by finite-size effects; converges to 2 as n → ∞)
- Noise: d ≈ 1.35 (dense random DAGs have near-total-order structure)

---

## 8. Epistemic Calibration

| Claim | Status | Evidence |
|-------|--------|----------|
| Causal sets form a thin category | **Established** | Standard categorical presentation of posets |
| Myrheim-Meyer estimator converges for infinite sprinklings | **Proven** | Myrheim 1978, Meyer 1988 |
| Benincasa-Dowker action recovers Einstein-Hilbert in continuum | **Proven** | Benincasa & Dowker 2010 |
| Chain-volume dimension scales as log(n)/log(L) | **Proven** | Brightwell & Gregory 1991 |
| The realization-sprinkling adjunction exists formally | **Refuted as stated (2026-12-27)** | No deterministic adjunction `|·| ⊣ S_ρ` exists (finite-vs-infinite Hom pigeonhole, Lean-checked). Sprinkling is a Markov kernel into `𝒢(Caus)`; see §5.2 (corrected). |
| The Hauptvermutung (faithful embedding uniqueness) | **Open conjecture** | Bombelli, Henson, Sorkin |
| Sheaf descent = manifold-likeness | **Refuted as stated (2026-12-27)** | The §2.3/§2.4 sheaf is vacuous and its site collapses. Replacement: chart-descent certificate on `Conv(C)` (§5.2 corrected) — its sufficiency/necessity for manifold-likeness is a **conjecture**, not a framing already established. |
| Curvature variance discriminates manifold from noise | **Withdrawn (2026-12-27)** | Computed with refuted §3.2 coefficients; raw extensive variance is not a gluing measure. Corrected discriminator `‖δ⁰R̂‖` proposed; recomputation owed, not claimed. |

### What is proven vs. what is conjectured

The **individual estimators** (MM dimension, BD action, chain-volume scaling)
are well-established in the causal set theory literature with rigorous proofs
of convergence.

The **categorical packaging** — treating the discrimination problem as a
sheaf extension problem with a Nerve-Realization adjunction — is a reframing
that makes the structure visible but has not been published in this exact
form. The stochastic nature of sprinkling means the adjunction requires
careful handling (likely via the Kleisli category of a probability monad
on **Meas** or **Stoch**).

The **empirical discrimination** between manifold and noise using curvature
variance is robust at the tested scales (n=40) but the theoretical
convergence rate as n → ∞ has not been proven here.

---

## 9. Finite-Size Effects and Limitations

### 9.1 The Dimension Suppression

The chain-volume dimension estimator gives d ≈ 1.53 for 2D Minkowski
with n=40 points. This is below the true dimension of 2 due to:

1. **Finite-size effects:** The longest chain in a small diamond is
   shorter than the asymptotic prediction L ~ c_d · n^{1/d}
2. **Box boundary effects:** Points near the boundary have truncated
   lightcones, reducing the maximum chain length
3. **Missing prefactor c_d:** The formula d = log(n)/log(L) ignores
   the dimension-dependent constant c_d

**[Corrected 2026-12-27]** Cause 3 is not one of three comparable
contributions — it is the dominant, exactly computable one. With
`c₂ = 2`, the prefactor alone predicts `d̂ = log 40 / log(2√40) ≈ 1.454`,
a suppression of ≈ 0.55 — *more* than the total observed suppression
(2 − 1.53 = 0.47). The prefactor therefore accounts for the entire
effect and overshoots: whatever finite-size and boundary effects remain
must push the estimate *upward*, from 1.454 toward 1.53, not downward as
causes 1–2 suggest. The original ordering of causes is therefore
misleading. As n → ∞ the naive estimator does converge to the true
dimension, but slowly: the prefactor bias is ≈ 0.18 even at n = 10⁶.
Use the corrected estimators of §3.1.

### 9.2 The MM Fraction Problem

The classical Myrheim-Meyer ordering fraction f_d is defined for infinite
causal diamonds. For finite rectangular boxes in 1+1D, the observed
fraction (~0.6-0.8) far exceeds the theoretical f_2 = 0.25 because:

1. The lightcone in 1+1D subtends most of the spatial extent
2. The rectangular box is not a causal diamond
3. Boundary effects increase the fraction of related pairs

This is why the implementation uses the chain-volume estimator as the
primary method, with MM as fallback only for cases where chain-volume
gives degenerate results.

### 9.3 Sheaf Gluing: Vacuous vs. Substantive

For small causal sets, the sheaf gluing condition may pass vacuously
(no restrictions between sections, so no overlap to check). The
curvature coherence check provides the substantive discrimination
even when the formal sheaf condition is vacuous.

For larger causal sets (n > 100), the restriction map structure becomes
rich enough for the sheaf condition to be substantive. This is the
regime where the full categorical machinery (sheaf descent + Kan
extensions) provides maximum power.

---

## 10. The Answer

### 10.1 The Universal Property

**A locally finite poset C is manifold-like if and only if the geometric
sheaf F on Caus(C) satisfies descent.**

**[Corrected 2026-12-27]** Withdrawn — see §5.2 (corrected). No such
equivalence is proved, and two of its three legs (the adjunction, the
η_C-isomorphism criterion) are refuted. The operational conditions below
are likewise superseded: (1) survives only with the prefactor-corrected
estimator of §3.1; (2) is replaced by the intensive coboundary
`‖δ⁰R̂‖` with the corrected §3.2 coefficients; (3) survives as the volume
fidelity clause of the descent certificate; (4) is valid only
off-image and for monotone observables (§5.3, corrected).

### 10.2 The Structural Proof of Reality

**[Corrected 2026-12-27] — downgraded.** There is no structural proof of
reality here, and the original §10.2 text is withdrawn. What the repaired
material actually establishes is narrower and, where formalized,
checkable:

- **Proved (Lean, core):** the original site, sheaf test, Kan test, and
  adjunction do not work, for the stated finite reasons; the corrected
  coefficients annihilate the required flat-space moments; KR posets
  bound strict chains at 2; exact chart transitions have vanishing Čech
  cocycle obstruction.
- **Established (literature):** the individual estimators (MM, BD,
  chain-volume scaling) converge for genuine sprinklings, with the
  corrected constants of §3.
- **Conjectured (this work, restated honestly):** a causal set that
  admits a chart-descent certificate on `Conv(C)` at tolerance `ε`
  (faithful local embeddings, volume fidelity, cocycle
  `ω_ijk ∈ B_ε(1_G)`), together with the corrected scaling tests and
  rejection of KR-type controls, is manifold-like in the operative sense
  — and conversely. This is a statistical-cohomological characterization
  *problem* with checkable local conditions. It is not an adjunction, not
  an equivalence of categories, and not a proof of reality.

```
INPUT:
  Site:        Conv(C) (order-convex subsets, causal covers)
  Channel:     P_ρ : Lor_d → 𝒢(Caus)  (Markov kernel, Giry monad)

OPERATIONS:
  Estimators:  MM with f_d = Γ(d+1)Γ(d/2) / (2Γ(3d/2))
               BD with layer weights (−2, 4, −2) [2D], (−1, 9, −16, 8) [4D]
               Dimension via prefactor-corrected inversion or slope regression
  Descent:     chart-descent certificate; obstruction ω_ijk = g_ij g_jk g_ik⁻¹
  Controls:    Kleitman–Rothschild posets, not dense transitive closures

OUTPUT:
  A checkable descent certificate + scaling consistency (conjectured
  characterization of manifold-likeness). No adjunction is claimed.
```

---

## 11. Future Work

1. **Scale to n > 1000:** Optimize interval computation with spatial
   indexing (KD-trees) to test convergence of dimension estimators.

2. **Curved manifolds:** Sprinkle into de Sitter, Schwarzschild, and FLRW
   spacetimes to verify that the BD action correctly detects curvature.

3. **Formalize the adjunction in Stoch:** The sprinkling functor is
   stochastic. Make the adjunction |·| ⊣ S_ρ precise in the Markov
   category (Fritz 2020) or the Kleisli category of the Giry monad.
   **[Corrected 2026-12-27]** Superseded: the obstruction of §5.2 is not
   stochasticity but cardinality — no adjunction with a deterministic
   left adjoint exists in any of these settings. The open work is the
   Markov-kernel channel plus the §5.2 descent certificate, not an
   adjunction.

4. **Cohomological obstruction:** Compute the sheaf cohomology H¹(Caus(C), F)
   and show that it vanishes for manifold-like posets (no obstruction
   to extending local geometry globally).
   **[Corrected 2026-12-27]** As stated this is not well-typed: `F` takes
   values in graded vector spaces of computed tuples on a collapsed site.
   The repaired obstruction is the non-abelian Čech cocycle `ω_ijk` of
   the chart-descent certificate on `Conv(C)` (§5.2, corrected).

5. **Spectral sequence integration:** Use Lambda-057 (spectral sequences)
   to compute the homology of the causal category filtered by interval
   size, connecting to persistent homology methods.

6. **Rust acceleration:** ~~Port the core interval computation and BD action
   to the `catkit_core` Rust crate for 100x performance on large sprinklings.~~
   **DONE.** Full Rust port in `anomalon_core/src/engines/causal_set.rs`.
   32/32 tests pass in 0.34s (15x faster than Python in debug mode).
   See: `ANA000000001-RUST-PORT-Lambda-060-Causal-Set-Rust-Engine.md`

---

## Appendix A: File Manifest

| File | Lines | Purpose |
|------|-------|---------|
| `anomalon_kernel/domain/invariants/catkit/causal_set.py` | ~950 | Lambda-060 implementation |
| `tests/test_causal_set.py` | ~550 | 51 tests (all passing) |
| `anomalon_kernel/domain/invariants/catkit/__init__.py` | Updated | Registered Lambda-060 exports |

## Appendix B: Dependency Graph

```
latch.py (Score)
    │
coend_calculus.py (FiniteCategory, Morphism)
    │
    ├── sheaf.py (Lambda-052: Presheaf, SheafCondition)
    │
    ├── kan.py (Lambda-051: LeftKan, RightKan, kan_pair)
    │
    └── causal_set.py (Lambda-060: THIS MODULE)
            │
            ├── CausalSet → causal_category() → FiniteCategory
            ├── GeometricSheaf → build_geometric_sheaf() → Presheaf
            ├── SheafCondition.verify_gluing() → tears / consistent
            ├── kan_pair() → KanExtensionPair → sandwich width
            └── manifold_likeness_test() → ManifoldLikenessVerdict
```

## Appendix C: How to Run

```bash
# Run all 51 tests
pytest tests/test_causal_set.py -v

# Run only the structural proof (manifold vs noise)
pytest tests/test_causal_set.py::TestManifoldLikeness -v

# Run with coverage
pytest tests/test_causal_set.py --cov=anomalon_kernel.domain.invariants.catkit.causal_set

# Quick smoke test
python -c "
from anomalon_kernel.domain.invariants.catkit.causal_set import (
    sprinkle_minkowski, random_poset, manifold_likeness_test
)

manifold = sprinkle_minkowski(40, dimension=2, seed=42)
noise = random_poset(40, edge_probability=0.3, seed=42)

v_m = manifold_likeness_test(manifold)
v_n = manifold_likeness_test(noise)

print(f'Manifold: confidence={v_m.confidence.v:.4f}, curv_var={v_m.curvature_variance:.1f}')
print(f'Noise:    confidence={v_n.confidence.v:.4f}, curv_var={v_n.curvature_variance:.1f}')
print(f'Discrimination: {v_m.confidence.v > v_n.confidence.v}')
"
```
