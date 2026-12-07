# The d=6 Closed Form W = (88 + 3√6)/100 Is Attained Exactly

> **STATUS UPDATE (2026-06-12, post-dating this note):** the matching
> upper bound referenced below as a "standing conjecture" has since
> been **proven** — max f = W exactly, two-sided — by the level-2
> exact certificate with deterministic closure
> (`evidence/global-wall-exact-certificate-2026-06-12.json`;
> independent checker `verify_global_certificate.py`).  This document
> is the attainment (lower-bound) half of that theorem; the text
> below is otherwise preserved as written at proof time.

(That W equals the wall — i.e. the true maximum — was, at the time of
writing, the standing upper-bound conjecture; what is proven here is
attainment of the value.)

Status: ATTAINMENT THEOREM (computer-verified in exact rational field
arithmetic, 2026-06-11; verifier `mub6_d6_wall_attainment_exact.py`,
evidence `d6-wall-attainment-exact-2026-06-11.json`).  Round-2 move 1
of the projector-polytope game; discovery provenance at the end.

## Statement

Work in C⁶ after the known MUB triple {Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁} with the
fourth-simplex feasibility f(v) = ‖R Q_v‖²/‖Q_v‖² (Lemma 1 of
PRODUCT_CEILING_LAW.md: f(v) = 1 − Σᵢⱼ(p_j⁽ⁱ⁾ − 1/6)²/(5/6)).  Then

    max_v f(v)  ≥  W = (88 + 3√6)/100 = 0.953484692283495…,

attained by an explicit algebraic vector v* whose overlap profile
against EVERY one of the three bases is the same multiset
{a, a, b, b, c, c} ("threefold democracy") with

    a = (21 + 6√2 − 3√3 + √6)/120,
    b = (21 − 6√2 + 3√3 + √6)/120,
    c = (9 − √6)/60.

The profile lives in Q(√2,√3): a and b are Galois conjugates under
(√2,√3) → (−√2,−√3) (which fixes √6), and c is fixed.  Its symmetric
functions are exact:

    e₁ = 1/2,   e₂ = (36 + √6)/480,   e₃ = (444 + 59√6)/144000,

and the Lemma-1 identity evaluates to W by pure field arithmetic:

    f = 1 − (36/5)[(a−1/6)² + (b−1/6)² + (c−1/6)²] = (88 + 3√6)/100.

The round-1 15-digit closed-form conjecture for the wall is therefore
exact as a LOWER bound on the true maximum; together with the round-1
sampled evidence (2048/2048 ascent restarts on this single plateau) the
standing conjecture is max f = W exactly.

## The witness

Symmetry reduction chain (each step labeled EXACT — verified in exact
arithmetic, here or in the verifier — or NUMERIC — machine-precision /
ascent-supported, certificate pending):

1. The triple admits an order-3 ray-set cycler U = C ⊗ V with
   C = HS (qubit Clifford cycling Z→X→Y) and V = F·diag(1, ω̄, ω̄)
   (qutrit Clifford cycling Z₃→Q₀→Q₁), ω = e^{2πi/3}.  U³ is scalar
   (= e^{−iπ/4}I); conjugation by U permutes the 18 configuration
   projectors, so f(Uv) = f(v).  [NUMERIC at machine precision;
   provenance, not load-bearing for the theorem.]
2. U's eigenvalues and dimensions: e^{−iπ/12} ↔ 3, e^{−3iπ/4} ↔ 2,
   e^{7iπ/12} ↔ 1, and W is attained inside the 3-dimensional
   eigenspace E.  The other two eigenspaces cap at 4/5 numerically
   (ascent-supported) — coinciding with, but not derived from, the
   product-ceiling value.
3. The Weyl element g = I₂ ⊗ X₃Z₃ stabilizes every basis of the triple
   ray-wise and commutes with U exactly ([U,g] = 0 at machine
   precision; the distinct eigenspace dimensions already force any
   projectively-commuting stabilizer element to commute exactly), so g
   preserves E.  Its restriction G_E has simple eigenvalues 1, ω, ω²,
   with joint eigenvectors w₀, w₁, w₂ ∈ Z[ζ₂₄]⁶ (ζ₂₄ = e^{iπ/12}),
   norms N₀ = N₂ = 3(3+√3), N₁ = 3(3−√3).  [EXACT: norms,
   orthogonality, and that each ŵ_k sits at feasibility EXACTLY 4/5 are
   verified in the verifier's exact stage.]  Every 2-coordinate plane
   in E also caps at 4/5 [NUMERIC, ascent-supported]: attaining W
   requires all three coordinates.  The witness, being in E, is of
   course a U-eigenvector; it is NOT a g-eigenvector — its g-orbit
   {v*, gv*, g²v*} has Gram rank 3.  (The unconstrained full-space
   ascent also finds maximizers off E — e.g. points whose U-orbit has
   Gram rank 3 — so the maximizer manifold is strictly larger than its
   intersection with E.)
4. With λ_k = e^{iθ_k}√(n_x/N_k) the coefficients on the UNNORMALIZED
   w_k (equivalently, in the basis ŵ_k = w_k/√N_k), and gauge θ₂ = 0:

       v* = √n_b e^{−iπ/3} ŵ₀ + √n_c e^{+iπ/3} ŵ₁ + √n_a ŵ₂,

       n_a = (13 + 2√30 − 3√5 − 2√6)/40,
       n_b = (13 − 2√30 + 3√5 − 2√6)/40,
       n_c = (7 + 2√6)/20 = (1 + √6)²/20,        n_a + n_b + n_c = 1.

   √5 enters the d=6 problem here: n_a and n_b are conjugate under
   σ: √5 → −√5, and the in-E maximizer set is two σ-conjugate g-orbits
   (≥ 6 rays: f is g-invariant, so gv*, g²v* are further maximizer
   rays).  CAUTION on the twin: σ acts on the PHASES too — it flips the
   signs of √(n_a n_c) and √(n_b n_c) (visible in their denested forms
   below), so the twin is NOT the naive amplitude swap (which evaluates
   to ≈ 0.8797, not W) but carries phase pattern (0, −π/3, +π/3) on
   amplitudes (√n_a, √n_c, √n_b) — that vector attains W with the same
   democratic profile.  The g-orbit accounts for the residual phase
   freedom: the phase triple is defined mod shifts by cube roots of
   unity on the (1, ω, ω²) components.

## Exact verification (no floats, no simplifier trust)

`mub6_d6_wall_attainment_exact.py` re-derives everything in
K = Q(ζ₂₄)(√5), degree 16 over Q, implemented as Fraction pairs over
Z[ζ₂₄] with Φ₂₄(x) = x⁸ − x⁴ + 1.  Key device: only PAIRWISE products
of the witness coefficients enter the overlaps, via the rank-1
coefficient Gram Λ_kl = λ̄_k λ_l, and every pairwise product denests
into K:

    √(n_a n_b) = (1 + √6)/20,
    √(n_a n_c) = (−√2 + 3√3 + 3√10 + √15)/40,
    √(n_b n_c) = (+√2 − 3√3 + 3√10 + √15)/40,
    √(N₀N₁) = √(N₁N₂) = 3√6,   √(N₀N₂) = N₀ = 3(3+√3).

The exact stage verifies, beyond the denestings (each checked by exact
squaring, including the triple-product sign compatibility
√(n_an_b)·√(n_an_c)·√(n_bn_c) = n_a n_b n_c):

- Lemma 1's own hypotheses for the constructed triple: each basis
  exactly orthonormal (all in-basis inner products) and the three bases
  exactly mutually unbiased (every cross overlap modulus-squared = 1/6);
- that the coefficient Gram Λ is Hermitian with REAL POSITIVE diagonal
  (exact ordered-field arguments: N₀, N₁ > 0 by rational squaring
  bounds; n_c = (1+√6)²/20 the square of a verified-real nonzero;
  n_a, n_b > 0 from n_a n_b = ((1+√6)/20)² > 0 with
  n_a + n_b = (13−2√6)/20 > 0), with vanishing 2×2 minors
  |Λ_kl|² = Λ_kk Λ_ll, the phase-coherence identity Λ₀₁Λ₁₂ = Λ₀₂Λ₁₁,
  and Λ₀₁, Λ₀₂ ≠ 0 — which together force Λ = λ̄_k λ_l for the explicit
  λ = (√Λ₀₀, Λ₀₁/√Λ₀₀, Λ₀₂/√Λ₀₀), the coefficient vector on the
  unnormalized w_k, so v* = Σ λ_k w_k exists and is unit
  (⟨v*,v*⟩ = Σ|λ_k|²N_k = Σ n_x = 1);
- the 18 overlaps p = Σ_kl Λ_kl s̄_k s_l (s_k = ⟨basis column, w_k⟩ ∈
  Z[ζ₂₄]) each EQUAL to a, b, or c, with per-basis counts {a:2,b:2,c:2};
- the Lemma-1 sum = W, the symmetric functions e₁, e₂, e₃, and the
  bonus fact that each joint eigenvector ŵ_k sits at feasibility
  EXACTLY 4/5.

All of it is Fraction arithmetic; the only trusted externals are
Lemma 1's proof (PRODUCT_CEILING_LAW.md, itself twice-refereed) and the
upper bound owned by the certificate lanes.

## Corollaries and structure

- Entangled advantage exact: W − 4/5 = (8 + 3√6)/100, the gap between
  the wall and the product ceiling f_prod ≤ 4/5 (PRODUCT_CEILING_LAW.md
  at a = 2, d = 6).  The witness's Schmidt vector across C²⊗C³ is the
  round-1 "third family" (0.7713…, 0.6364…).
- The conjugate stationary value: applying √6 → −√6 to the whole
  configuration predicts a stationary point at W′ = (88 − 3√6)/100 with
  the conjugate profile; not yet located numerically (saddle, not
  reachable by ascent) — open.
- e₃'s loop-4 rational fit 223/54564 is REFUTED: the exact value
  (444 + 59√6)/144000 is irrational, and the rational fit differs from
  it by 5.8e-11 — within loop 4's stated 6e-11 residual, which is
  precisely why float64 coordinates could not decide it (coordinate
  precision at a quadratic maximum is roughly half the value's digits).
- Field ladder of the wall: profile in Q(√2,√3); eigenbasis moduli in
  Q(√5,√6); pairwise coefficient products in Q(√2,√3,√5).  The
  appearance of √5 at d = 6 is new structure with no counterpart in the
  product-ceiling law (which is rational in d).

## Discovery provenance (how the numbers were found)

60-digit Newton polish of the stationarity equation A_v v = μv
(A_v = Σ t_j P_j, the Lemma-1 gradient form — no projector machinery
needed) drove the maximizer's COORDINATES to ~1e-55, after which PSLQ
integer-relation fits over [1, √2, √3, √6], [1, √5, √6, √30] and
degree-4 minimal polynomials identified every quantity; all fits were
then re-verified exactly (the verifier is float-free).  The 15-digit
stage had already found a, b, c and e₂ but produced a WRONG e₃ fit —
the maximizer's coordinates carry only ~half the value's precision at a
quadratic maximum, which is exactly why the Newton/PSLQ pipeline at
60 digits was decisive.

## Open (owned by other lanes)

- UPPER bound max f ≤ W: interval/SOS certificate over E (now a
  2-complex-parameter problem after the symmetry reduction — much
  smaller than CP⁵) or full-space SOS; Lean formalization target.
- The W′ saddle hunt; the full stabilizer orbit count of the maximizer
  set in CP⁵; the Hessian signature on the proper real tangent (the
  round-1 probe bug remains flagged).
