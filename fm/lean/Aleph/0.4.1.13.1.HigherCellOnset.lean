import Aleph.«0.4.1.13.0.CoveringDescent»

/-!
# Aleph.Discovery.HigherCellOnset

AuthorityEffect: None.

Piece 6 of the expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`: paper 070
(higher-cell cochain projection and retraction dynamics,
PO-034; manuscript fetched in full 2026-12-13, 79 KB) and
paper 010 Theorem 5.16 (finite polynomial onset-or-invariance
certificate; manuscript fetched in full 2026-12-13, 285 KB,
section 5.16).

070 statements, as fetched (ledger PO034-C1..C8; the
manuscript body uses theorem numbers, not C-labels, and
C1-NS no-signalling/holonomy is absent from the manuscript):
- C5 = Thm 5.2 finite scalar Hodge decomposition.  Finite
  residue here: the hollow/filled triangle in exact integer
  form (scaled by 3), component uniqueness, potential
  non-uniqueness, harmonic kernel computation.  General
  existence of the orthogonal decomposition for arbitrary
  complexes is a standard-theorem Term (finite rational
  linear algebra construction), not asserted here.
- The section-5 asides, which are NOT part of C5/C6 proper:
  `(1,1,-2)` is a coboundary under cyclic orientation
  (exact, refuting a non-exact reading; control `(1,1,1)`
  has circulation 3 and is not a coboundary), and the
  cokernel of `[2]` as a ring-change fence.  The `[2]`
  fixture is the same obstruction as 060's
  (`CoveringDescent.cokernel_two_int_obstruction`), reused,
  not rebuilt; the roles differ (060: descent obstruction;
  070: coefficient-ring record), the arithmetic is one.
- C6 finite algebra: graded-square sign
  `D^2 = dh^2 + dv^2 + (-1)^p C` for 2x2 integer matrices
  (sign flip on the `(p+1,q)` leg is load-bearing),
  commuting + nilpotent implies `D^2 = 0`, the manuscript
  sign example `C = -(1,-1)`.  The semigroup coefficient
  half is analytic: only its tangency algebra is formalized,
  with the genuine-retraction identity as an explicit
  hypothesis, plus a countermodel when it is dropped.
  No equality between square defect and semigroup
  coefficient is asserted (manuscript fence retained).
- Chain-retraction witness (section 6 tail, unnumbered):
  split projection `epsilon` with retraction defect
  `Phi_ret = 2` over the zero discarded differential and
  `0` over the identity discarded differential, exact
  entrywise `l1`.  Split projection alone is not a
  deformation retract; the homotopy witness is the extra
  data and can fail identically.
- C1/C2 projector algebra finite residue: `Q = I - P`
  idempotent, `PQ = 0`; commuting idempotents give
  idempotent `R = (I-E)(I-F)`; proper-support annihilation
  `E Z = Z` implies `(I-E) Z = 0`.  Tensor/partial-trace
  instantiation, trace norms, dynamics (C3), polar duality
  (C4), schema (C7) and perturbation bounds (C8) are priced
  Terms; nothing here establishes them.

010 Theorem 5.16, as fetched: `f` polynomial of degree at
most `p`, `f(m) = 0` (load-bearing, omitted from the prior
ledger row), `R(t) = f(e^{tA} m)`, lifted cyclic dimension
`1 <= kappa = dim span{L^j z_m} <= binom(n+p,p)` (cumulative
symmetric-power dimension, hockey-stick; kappa is the
LIFTED dimension, not `dim span{A^j m}`), `R` identically
zero iff jets `R^{(j)}(0) = 0` for `0 <= j < kappa`, else
onset in `1..kappa-1`.  Finite core formalized here over
`Int`: a jet sequence satisfying the annihilator recurrence
vanishes everywhere iff its first `kappa` jets vanish;
onset witness form; `kappa = 1` forces persistent zero;
dropping `f(m) = 0` admits onset 0 (countermodel);
recurrence at `j = 0` alone is insufficient (countermodel);
sharpness at `p = 2` (onset `2 = kappa - 1`, jets of
`(e^t-1)^2`); vector annihilator plus linear readout gives
the output recurrence, while an output recurrence alone
does not certify the model (countermodel).  Symmetric
powers/polarization, minimal-polynomial existence,
`kappa = dim C_m`, matrix exponential/analyticity, and the
Cor 5.17 / Prop 5.20 quantum identifications are priced
Terms supplied as certificate hypotheses.

Owner recovery (statement level): Aleph
`0.4.4.0.14.Cochain` owns general `d^2 = 0`
(`coboundary_square_zero`) and `0.4.1.0.0.IntegerCochains`
the flat triangle fixture; neither owns the Hodge
triangle computation, graded square, or chain-retraction
defect.  No Aleph owner for cyclic span / minimal
polynomial / onset / jets / linear-recurrence vanishing
(search_code: 0 relevant hits in `fm/lean/Aleph`; Math-layer
owners are Mathlib-based, not importable).  Pfp Gluing
triple flatness and 060 curvature are different carriers.
-/

namespace Aleph.Discovery.HigherCellOnset

/-! ## 070 section 5 aside: `(1,1,-2)` is exact -/

/-- Cyclic-orientation coboundary on the triangle:
vertex values to edge differences `(01, 12, 20)`. -/
def d0cyc (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.1 - v.1, v.2.2 - v.2.1, v.1 - v.2.2)

/-- Circulation invariant: coboundaries have edge sum 0. -/
theorem d0cyc_sum (v : Int × Int × Int) :
    (d0cyc v).1 + (d0cyc v).2.1 + (d0cyc v).2.2 = 0 := by
  obtain ⟨a, b, c⟩ := v; unfold d0cyc; dsimp only; omega

/-- Manuscript: `(1,1,-2)` is the coboundary of `(0,1,2)`.
It is exact; a non-exact reading does not hold. -/
theorem one_one_neg_two_exact : d0cyc (0, 1, 2) = (1, 1, -2) := by
  decide

/-- Control: `(1,1,1)` has circulation 3, not a coboundary. -/
theorem one_one_one_not_exact :
    ¬ ∃ v : Int × Int × Int, d0cyc v = (1, 1, 1) := by
  rintro ⟨v, hv⟩
  have h := d0cyc_sum v
  rw [hv] at h
  dsimp only at h
  omega

/-! ## 070 C5: hollow/filled triangle Hodge, exact scaled form

Edge order `(01), (02), (12)` (manuscript), distinct from
the cyclic orientation above. -/

/-- Triangle coboundary `d0 v = (v1-v0, v2-v0, v2-v1)`. -/
def d0tri (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.1 - v.1, v.2.2 - v.1, v.2.2 - v.2.1)

/-- Filled-triangle face map `d1 e = e01 - e02 + e12`. -/
def d1tri (e : Int × Int × Int) : Int := e.1 - e.2.1 + e.2.2

/-- `d1 (d0 v) = 0` on the triangle (general owner:
`Aleph.«0.4.4.0.14.Cochain».coboundary_square_zero`). -/
theorem d1_d0_tri (v : Int × Int × Int) : d1tri (d0tri v) = 0 := by
  obtain ⟨a, b, c⟩ := v; unfold d1tri d0tri; dsimp only; omega

/-- The hollow cycle cochain. -/
def cycleTri : Int × Int × Int := (1, -1, 1)

theorem d1_cycleTri : d1tri cycleTri = 3 := by decide

/-- The cycle is not a coboundary (positive detection:
`d1` fires on it, vanishes on coboundaries). -/
theorem cycleTri_not_exact :
    ¬ ∃ v : Int × Int × Int, d0tri v = cycleTri := by
  rintro ⟨v, hv⟩
  have h := d1_d0_tri v
  rw [hv, d1_cycleTri] at h
  omega

/-- Hollow Laplacian `Delta_h = d0 d0^*` (no face term),
entrywise from the manuscript matrix. -/
def lapHollow (e : Int × Int × Int) : Int × Int × Int :=
  (2 * e.1 + e.2.1 - e.2.2, e.1 + 2 * e.2.1 + e.2.2,
   -e.1 + e.2.1 + 2 * e.2.2)

/-- Filled Laplacian: hollow plus `d1^* d1`. -/
def lapFilled (e : Int × Int × Int) : Int × Int × Int :=
  ((lapHollow e).1 + d1tri e * cycleTri.1,
   (lapHollow e).2.1 + d1tri e * cycleTri.2.1,
   (lapHollow e).2.2 + d1tri e * cycleTri.2.2)

/-- Hollow: the cycle is harmonic, `Delta_h c = 0`,
`c ≠ 0`, so `dim ker Delta_1 ≥ 1` (manuscript: `= 1`). -/
theorem lapHollow_cycleTri : lapHollow cycleTri = (0, 0, 0) := by
  decide

/-- Hollow harmonic kernel is exactly the cycle line:
`Delta_h e = 0` forces `e = e.1 • c`. -/
theorem lapHollow_ker (e : Int × Int × Int)
    (h : lapHollow e = (0, 0, 0)) :
    e.2.1 = -e.1 ∧ e.2.2 = e.1 := by
  obtain ⟨a, b, c⟩ := e
  unfold lapHollow at h
  injection h with h1 h23
  injection h23 with h2 h3
  dsimp only at h1 h2 h3 ⊢
  omega

/-- Filled: `Delta_f = 3 I` entrywise (manuscript). -/
theorem lapFilled_eq_three (e : Int × Int × Int) :
    lapFilled e = (3 * e.1, 3 * e.2.1, 3 * e.2.2) := by
  obtain ⟨a, b, c⟩ := e
  unfold lapFilled lapHollow d1tri cycleTri
  dsimp only
  simp only [Prod.mk.injEq]
  omega

/-- Filling kills the harmonic space: `ker Delta_f = 0`.
The hollow cycle disappears on filling. -/
theorem lapFilled_ker (e : Int × Int × Int)
    (h : lapFilled e = (0, 0, 0)) : e = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := e
  rw [lapFilled_eq_three] at h
  injection h with h1 h23
  injection h23 with h2 h3
  dsimp only at h1 h2 h3
  simp only [Prod.mk.injEq]
  constructor
  · omega
  constructor <;> omega

/-- Orthogonality: coboundaries are orthogonal to the cycle
(the `im d0 ⊥ ker Delta` leg of Hodge on this carrier). -/
theorem dot_d0tri_cycleTri (v : Int × Int × Int) :
    (d0tri v).1 * cycleTri.1 + (d0tri v).2.1 * cycleTri.2.1
      + (d0tri v).2.2 * cycleTri.2.2 = 0 := by
  obtain ⟨a, b, c⟩ := v; unfold d0tri cycleTri; dsimp only; omega

/-- Hodge decomposition, hollow triangle, scaled by 3 to
stay in `Int`: `3e = d0 α + (d1 e) • c` with explicit
potential `α = (0, 3e01 - d1 e, 3e02 + d1 e)`.  Over `Rat`
this is `e = d0 (α/3) + ((d1 e)/3) • c`: exact part plus
harmonic part, no coexact part (hollow). -/
theorem hodge_hollow_scaled (e : Int × Int × Int) :
    (3 * e.1, 3 * e.2.1, 3 * e.2.2)
      = ((d0tri (0, 3 * e.1 - d1tri e, 3 * e.2.1 + d1tri e)).1
          + d1tri e * cycleTri.1,
         (d0tri (0, 3 * e.1 - d1tri e, 3 * e.2.1 + d1tri e)).2.1
          + d1tri e * cycleTri.2.1,
         (d0tri (0, 3 * e.1 - d1tri e, 3 * e.2.1 + d1tri e)).2.2
          + d1tri e * cycleTri.2.2) := by
  obtain ⟨a, b, c⟩ := e
  unfold d0tri d1tri cycleTri
  dsimp only
  simp only [Prod.mk.injEq]
  omega

/-- Hodge components are unique (hollow): if
`d0 v + t • c = d0 v' + t' • c` then `t = t'` and the exact
components agree.  Potentials need not be unique
(next theorem). -/
theorem hodge_components_unique
    (v v' : Int × Int × Int) (t t' : Int)
    (h : ((d0tri v).1 + t * cycleTri.1,
          (d0tri v).2.1 + t * cycleTri.2.1,
          (d0tri v).2.2 + t * cycleTri.2.2)
        = ((d0tri v').1 + t' * cycleTri.1,
           (d0tri v').2.1 + t' * cycleTri.2.1,
           (d0tri v').2.2 + t' * cycleTri.2.2)) :
    t = t' ∧ d0tri v = d0tri v' := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := v'
  unfold d0tri cycleTri at h
  unfold d0tri
  dsimp only at h ⊢
  injection h with h1 h23
  injection h23 with h2 h3
  constructor
  · omega
  · simp only [Prod.mk.injEq]
    constructor
    · omega
    constructor <;> omega

/-- Potentials are not unique: constants are in `ker d0`. -/
theorem d0tri_const (a : Int) : d0tri (a, a, a) = (0, 0, 0) := by
  unfold d0tri
  dsimp only
  simp only [Prod.mk.injEq]
  constructor
  · omega
  constructor <;> omega

/-! ## 070 C6 finite algebra: graded square, 2x2 Int matrices -/

/-- 2x2 integer matrix as `(a, b, c, d)` row-major. -/
abbrev Mat2 := Int × Int × Int × Int

def matMul (m n : Mat2) : Mat2 :=
  (m.1 * n.1 + m.2.1 * n.2.2.1, m.1 * n.2.1 + m.2.1 * n.2.2.2,
   m.2.2.1 * n.1 + m.2.2.2 * n.2.2.1,
   m.2.2.1 * n.2.1 + m.2.2.2 * n.2.2.2)

def matAdd (m n : Mat2) : Mat2 :=
  (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 + n.2.2.2)

def matSub (m n : Mat2) : Mat2 :=
  (m.1 - n.1, m.2.1 - n.2.1, m.2.2.1 - n.2.2.1, m.2.2.2 - n.2.2.2)

def matSmul (s : Int) (m : Mat2) : Mat2 :=
  (s * m.1, s * m.2.1, s * m.2.2.1, s * m.2.2.2)

def matZero : Mat2 := (0, 0, 0, 0)
def matId : Mat2 := (1, 0, 0, 1)

/-- Graded-square defect `C = dh dv - dv dh` (single
bidegree form of `C^{p,q} = dh^{p,q+1} dv^{p,q} -
dv^{p+1,q} dh^{p,q}`). -/
def squareDefect (dh dv : Mat2) : Mat2 :=
  matSub (matMul dh dv) (matMul dv dh)

/-- C6: totalization `D = dh + (-1)^p dv`, `s = (-1)^p`.
The sign flips on the `(p+1, q)` leg, so the mixed
component of `D^2` is `s (dh1 dv0 - dv1 dh0) = s C`, while
the pure components are `dh1 dh0` and `dv1 dv0`.  This is
the finite content of `D^2 = dh^2 + dv^2 + (-1)^p C`; a
single-matrix model without the sign flip would give
`s (dh dv + dv dh)` and is NOT the manuscript statement. -/
theorem graded_square (dh0 dh1 dv0 dv1 : Mat2) (s : Int)
    (hs : s = 1 ∨ s = -1) :
    matAdd (matMul dh1 (matSmul s dv0))
        (matMul (matSmul (-s) dv1) dh0)
      = matSmul s (matSub (matMul dh1 dv0) (matMul dv1 dh0))
    ∧ matMul (matSmul s dv1) (matSmul s dv0) = matMul dv1 dv0 := by
  obtain ⟨a, b, c, d⟩ := dh0
  obtain ⟨a1, b1, c1, d1⟩ := dh1
  obtain ⟨e, f, g, h⟩ := dv0
  obtain ⟨e1, f1, g1, h1⟩ := dv1
  rcases hs with rfl | rfl <;>
    unfold matMul matAdd matSmul matSub <;>
    dsimp only <;> simp only [Prod.mk.injEq] <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- Commuting double complex: nilpotent legs plus `C = 0`
give every `D^2` component zero. -/
theorem graded_square_commuting (dh0 dh1 dv0 dv1 : Mat2)
    (s : Int) (hs : s = 1 ∨ s = -1)
    (hh : matMul dh1 dh0 = matZero)
    (hv : matMul dv1 dv0 = matZero)
    (hc : matSub (matMul dh1 dv0) (matMul dv1 dh0) = matZero) :
    matAdd (matMul dh1 (matSmul s dv0))
        (matMul (matSmul (-s) dv1) dh0) = matZero
    ∧ matMul dh1 dh0 = matZero
    ∧ matMul (matSmul s dv1) (matSmul s dv0) = matZero := by
  obtain ⟨hmix, hpure⟩ := graded_square dh0 dh1 dv0 dv1 s hs
  refine ⟨?_, hh, ?_⟩
  · rw [hmix, hc]
    unfold matSmul matZero
    simp
  · rw [hpure, hv]

/-- Manuscript sign example: `dh = (1,-1)` row,
`dv^{0,0} = I`, `dv^{1,0} = 2`, so
`C = (1,-1) - 2(1,-1) = -(1,-1)`.  Row-vector form. -/
theorem square_sign_example :
    ((1 : Int) * 1 + (-1) * 0 - 2 * 1,
     (1 : Int) * 0 + (-1) * 1 - 2 * (-1)) = (-1, 1) := by
  decide

/-! ## 070 C1/C2 projector algebra residue -/

/-- C1: `P` idempotent implies `Q = I - P` idempotent. -/
theorem q_idempotent (p : Mat2) (hp : matMul p p = p) :
    matMul (matSub matId p) (matSub matId p) = matSub matId p := by
  obtain ⟨a, b, c, d⟩ := p
  unfold matMul at hp
  unfold matMul matSub matId
  dsimp only at hp ⊢
  injection hp with h1 h23
  injection h23 with h2 h34
  injection h34 with h3 h4
  simp only [Prod.mk.injEq]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- C1: `P Q = 0` for `Q = I - P`, `P` idempotent. -/
theorem p_q_zero (p : Mat2) (hp : matMul p p = p) :
    matMul p (matSub matId p) = matZero := by
  obtain ⟨a, b, c, d⟩ := p
  unfold matMul at hp
  unfold matMul matSub matId matZero
  dsimp only at hp ⊢
  injection hp with h1 h23
  injection h23 with h2 h34
  injection h34 with h3 h4
  simp only [Prod.mk.injEq]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- C2 Prop 4.2b algebra: commuting idempotents `E, F` give
idempotent `R = (I-E)(I-F)` (the `R_k` mechanism at
`k = 2`; tensor instantiation priced). -/
theorem r_idempotent (e f : Mat2)
    (he : matMul e e = e) (hf : matMul f f = f)
    (hcomm : matMul e f = matMul f e) :
    matMul (matMul (matSub matId e) (matSub matId f))
        (matMul (matSub matId e) (matSub matId f))
      = matMul (matSub matId e) (matSub matId f) := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨e', f', g', h'⟩ := f
  unfold matMul at he hf hcomm
  unfold matMul matSub matId
  dsimp only at he hf hcomm ⊢
  injection he with e1 e23
  injection e23 with e2 e34
  injection e34 with e3 e4
  injection hf with f1 f23
  injection f23 with f2 f34
  injection f34 with f3 f4
  injection hcomm with c1 c23
  injection c23 with c2 c34
  injection c34 with c3 c4
  simp only [Prod.mk.injEq]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- Proper-support annihilation, vector form: `E Z = Z`
implies `(I - E) Z = 0` (2-vector form of `R_k Z = 0` for
reference-factorized proper-support variations). -/
theorem proper_support_annihilated
    (e : Mat2) (z : Int × Int)
    (hz : (e.1 * z.1 + e.2.1 * z.2,
           e.2.2.1 * z.1 + e.2.2.2 * z.2) = z) :
    ((1 - e.1) * z.1 + (0 - e.2.1) * z.2,
     (0 - e.2.2.1) * z.1 + (1 - e.2.2.2) * z.2) = (0, 0) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨e1, e2, e3, e4⟩ := e
  dsimp only at hz ⊢
  injection hz with h1 h2
  simp only [Prod.mk.injEq]
  constructor <;> grind

/-! ## 070 Prop 6.2 tangency algebra (analytic half priced)

`K = P A n + H(a,n)`.  Tangency `P K = K` uses the
genuine-retraction identity, supplied here as the explicit
hypothesis `P (H(a,n)) = H(a,n)` together with `P^2 = P`.
A supplied Hessian vector is not certified by this. -/

/-- Apply a 2x2 matrix to a 2-vector. -/
def matVec (m : Mat2) (z : Int × Int) : Int × Int :=
  (m.1 * z.1 + m.2.1 * z.2, m.2.2.1 * z.1 + m.2.2.2 * z.2)

theorem matVec_idempotent_apply (p : Mat2) (hp : matMul p p = p)
    (z : Int × Int) : matVec p (matVec p z) = matVec p z := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨x, y⟩ := z
  unfold matMul at hp
  unfold matVec
  dsimp only at hp ⊢
  injection hp with h1 h23
  injection h23 with h2 h34
  injection h34 with h3 h4
  simp only [Prod.mk.injEq]
  constructor <;> grind

/-- Tangency: `P K = K` given projector `P` and the
retraction-identity hypothesis on the Hessian term. -/
theorem semigroup_coeff_tangent (p a : Mat2) (n h : Int × Int)
    (hp : matMul p p = p) (hh : matVec p h = h) :
    matVec p ((matVec p (matVec a n)).1 + h.1,
              (matVec p (matVec a n)).2 + h.2)
      = ((matVec p (matVec a n)).1 + h.1,
         (matVec p (matVec a n)).2 + h.2) := by
  have h1 := matVec_idempotent_apply p hp (matVec a n)
  obtain ⟨h1', h2'⟩ := h
  unfold matVec at h1 hh ⊢
  dsimp only at h1 hh ⊢
  injection h1 with g1 g2
  injection hh with k1 k2
  simp only [Prod.mk.injEq]
  constructor <;> grind

/-- Drop-one countermodel: without the retraction identity,
tangency fails.  `P = diag(1,0)`, `A = 0`, `H(a,n) = (0,1)`:
`K = (0,1)`, `P K = (0,0) ≠ K`. -/
theorem semigroup_coeff_not_tangent_without_identity :
    matVec (1, 0, 0, 0)
        ((matVec (1, 0, 0, 0) (matVec (0, 0, 0, 0) (0, 0))).1 + 0,
         (matVec (1, 0, 0, 0) (matVec (0, 0, 0, 0) (0, 0))).2 + 1)
      ≠ ((matVec (1, 0, 0, 0) (matVec (0, 0, 0, 0) (0, 0))).1 + 0,
         (matVec (1, 0, 0, 0) (matVec (0, 0, 0, 0) (0, 0))).2 + 1) := by
  decide

/-! ## 070 section 6 tail: chain-retraction defect witness

`C^0 = Q d0 ⊕ Q s0`, `C^1 = Q s1`, `D^0 = Q d0`, `D^1 = 0`,
`i, r` split projection, `epsilon = 1 - ir`,
`d s0 = dS • s1`, `dS ∈ {0, 1}`.  Integer form.  Homotopy
`h s1 = (a, b)` in `(d0, s0)` coordinates.  Total entrywise
`l1` defect: degree-0 part `|a dS| + |1 - b dS|` plus
degree-1 part `|1 - b dS|`. -/

/-- Integer absolute value. -/
def rabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem rabs_nonneg (a : Int) : 0 ≤ rabs a := by
  unfold rabs; split <;> omega

/-- Retraction defect of the witness at homotopy `(a, b)`
and discarded differential `dS`. -/
def retDefect (dS a b : Int) : Int :=
  rabs (a * dS) + rabs (1 - b * dS) + rabs (1 - b * dS)

/-- Zero discarded differential: defect is exactly 2 for
EVERY homotopy.  Split projection is not a deformation
retract; `Phi_ret(epsilon) = 2`. -/
theorem retDefect_zero_differential (a b : Int) :
    retDefect 0 a b = 2 := by
  unfold retDefect rabs
  simp only [Int.mul_zero, Int.sub_zero]
  decide

/-- Identity discarded differential: homotopy `(0, 1)`
gives defect 0; `epsilon = d h + h d`. -/
theorem retDefect_identity_differential :
    retDefect 1 0 1 = 0 := by
  decide

/-- The same split projection, two defect values: the
defect is a property of the discarded differential, not of
the split projection alone.  Separation statement. -/
theorem retDefect_separation :
    (∀ a b : Int, retDefect 0 a b = 2)
      ∧ (∃ a b : Int, retDefect 1 a b = 0) :=
  ⟨retDefect_zero_differential, 0, 1, retDefect_identity_differential⟩

/-- This matrix calculation checks `epsilon^2 = epsilon` on `C^0` (matrix form, `epsilon =
diag(0,1)`), in both `dS` cases -- this much holds without
any homotopy. -/
theorem epsilon_idempotent :
    matMul (0, 0, 0, 1) (0, 0, 0, 1) = (0, 0, 0, 1) := by
  decide

/-- Differential from the split degree-zero coordinates to degree one. -/
def splitDifferential (dS : Int) (v : Int × Int) : Int := dS * v.2

/-- The discarded summand in degree zero. -/
def epsilonZero (v : Int × Int) : Int × Int := (0, v.2)

/-- The whole degree-one group is discarded because D¹ is zero. -/
def epsilonOne (z : Int) : Int := z

/-- The two composites commute on the split complex for any integer dS.
Both reduce to dS * y. Changing either map now changes the proposition. -/
theorem epsilon_chain_map (dS x y : Int) :
    splitDifferential dS (epsilonZero (x, y)) =
      epsilonOne (splitDifferential dS (x, y)) := rfl

/-! ## Cokernel `[2]`: same fixture as 060, different role -/

/-- 070's ring-change fence is 060's descent obstruction:
one arithmetic fact, reused from `CoveringDescent`, not
rebuilt.  Integer cokernel retains the class of 1;
rational cokernel kills it; a vanishing report must record
the ring change. -/
theorem cokernel_two_same_as_060 :
    (¬ ∃ x : Int, 2 * x = 1)
      ∧ (∃ x : Rat, 2 * x = 1 ∧ ∀ y : Rat, 2 * y = 1 → y = x) :=
  ⟨Aleph.Discovery.CoveringDescent.cokernel_two_int_obstruction,
   Aleph.Discovery.CoveringDescent.cokernel_two_rat_solvable⟩

/-! ## 010 Thm 5.16 finite core: recurrence onset certificate -/

/-- Finite sum `f 0 + ... + f (k-1)` over `Int`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_zero_of {f : Nat → Int} {k : Nat}
    (h : ∀ i, i < k → f i = 0) : sumTo f k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumTo
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]
    omega

/-- Annihilator recurrence of order `kappa` with
coefficients `q`: `b (j+kappa) = -∑_{i<kappa} q_i b (j+i)`
for ALL `j`.  This is the jet recurrence supplied by the
lifted annihilator `a(L) z_m = 0`; checking it on outputs
alone does not certify the model (see countermodel below). -/
def Recurrence (b : Nat → Int) (q : Nat → Int) (kappa : Nat) :
    Prop :=
  ∀ j, b (j + kappa) = -sumTo (fun i => q i * b (j + i)) kappa

/-- Thm 5.16 finite core, vanishing direction: first
`kappa` jets vanish (`0 ≤ j < kappa`) plus the recurrence
implies every jet vanishes.  Analyticity (`R ≡ 0` from all
jets) is a priced Term. -/
theorem recurrence_vanishing {b : Nat → Int} {q : Nat → Int}
    {kappa : Nat} (hrec : Recurrence b q kappa)
    (hfirst : ∀ j, j < kappa → b j = 0) :
    ∀ j, b j = 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases hj : j < kappa
    · exact hfirst j hj
    · have hge : kappa ≤ j := Nat.le_of_not_lt hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + kappa :=
        ⟨j - kappa, by omega⟩
      rw [hrec j']
      have hz : sumTo (fun i => q i * b (j' + i)) kappa = 0 := by
        apply sumTo_zero_of
        intro i hi
        rw [ih (j' + i) (by omega)]
        omega
      rw [hz]; omega

/-- Converse is immediate: all jets vanish implies first
`kappa` vanish.  Together: the iff of Thm 5.16 at jet
level. -/
theorem recurrence_vanishing_iff {b : Nat → Int} {q : Nat → Int}
    {kappa : Nat} (hrec : Recurrence b q kappa) :
    (∀ j, b j = 0) ↔ (∀ j, j < kappa → b j = 0) :=
  ⟨fun h j _ => h j, recurrence_vanishing hrec⟩

/-- Onset bound, contrapositive (choice-free): if `b 0 = 0`
(the `f(m) = 0` hypothesis) and jets `1..kappa-1` vanish,
every jet vanishes.  Equivalently a nonzero jet forces a
nonzero jet at some onset `1 ≤ j ≤ kappa-1`. -/
theorem onset_bound_contrapositive {b : Nat → Int}
    {q : Nat → Int} {kappa : Nat} (hrec : Recurrence b q kappa)
    (hb0 : b 0 = 0)
    (hmid : ∀ j, 1 ≤ j → j ≤ kappa - 1 → b j = 0) :
    ∀ j, b j = 0 := by
  apply recurrence_vanishing hrec
  intro j hj
  by_cases hj0 : j = 0
  · rw [hj0]; exact hb0
  · exact hmid j (by omega) (by omega)

/-- Onset witness form: nonzero somewhere plus `b 0 = 0`
gives a nonzero jet at onset `1 ≤ j ≤ kappa - 1`.
Classical search over the finite window; classified in the
axiom audit. -/
theorem onset_witness {b : Nat → Int} {q : Nat → Int}
    {kappa : Nat} (hrec : Recurrence b q kappa)
    (hb0 : b 0 = 0) (hne : ∃ j, b j ≠ 0) :
    ∃ j, 1 ≤ j ∧ j ≤ kappa - 1 ∧ b j ≠ 0 := by
  by_cases hcon : ∃ j, 1 ≤ j ∧ j ≤ kappa - 1 ∧ b j ≠ 0
  · exact hcon
  · exfalso
    obtain ⟨j, hj⟩ := hne
    apply hj
    apply onset_bound_contrapositive hrec hb0 _ j
    intro i hi1 hi2
    by_cases hbi : b i = 0
    · exact hbi
    · exact absurd ⟨i, hi1, hi2, hbi⟩ hcon

/-- `kappa = 1` and `f(m) = 0` force persistent zero
(manuscript: onset range empty). -/
theorem kappa_one_persistent_zero {b : Nat → Int}
    {q : Nat → Int} (hrec : Recurrence b q 1) (hb0 : b 0 = 0) :
    ∀ j, b j = 0 :=
  recurrence_vanishing hrec (fun j hj => by
    have : j = 0 := by omega
    rw [this]; exact hb0)

/-- Drop-one countermodel: without `f(m) = 0`, onset 0
occurs under a valid recurrence.  `b = (1,0,0,...)`,
`kappa = 1`, `q_0 = 0`.  The `1 ≤ onset` endpoint is
exactly the omitted hypothesis. -/
theorem onset_zero_without_fm_zero :
    Recurrence (fun j => if j = 0 then 1 else 0) (fun _ => 0) 1
      ∧ (fun j => if j = 0 then (1 : Int) else 0) 0 ≠ 0 := by
  constructor
  · intro j
    simp [sumTo]
  · decide

/-- Recurrence at `j = 0` alone is insufficient:
`b = (0,0,0,1,0,...)`, `kappa = 2`, `q = 0` satisfies the
`j = 0` instance and first-`kappa` vanishing, but onset
`3 > kappa - 1`.  The recurrence must hold for all `j`
(i.e. come from a vector annihilator, not one output
relation). -/
theorem recurrence_at_zero_insufficient :
    (fun j => if j = 3 then (1 : Int) else 0) (0 + 2)
      = -sumTo (fun i => 0 * (fun j => if j = 3 then (1 : Int)
          else 0) (0 + i)) 2
    ∧ (∀ j, j < 2 → (fun j => if j = 3 then (1 : Int) else 0) j = 0)
    ∧ (fun j => if j = 3 then (1 : Int) else 0) 3 ≠ 0 := by
  refine ⟨?_, ?_, by decide⟩
  · decide
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide

/-- Sharpness jets at `p = 2`: `b_j = 2^j - 2` for `j ≥ 1`,
`b_0 = 0` (jets of `(e^t - 1)^2`; exponential reading is a
Term, the sequence and recurrence are exact). -/
def sharpJets (j : Nat) : Int :=
  if j = 0 then 0 else 2 ^ j - 2

theorem sharpJets_values :
    sharpJets 0 = 0 ∧ sharpJets 1 = 0 ∧ sharpJets 2 = 2 := by
  decide

/-- Sharpness recurrence: annihilator `s(s-1)(s-2)`,
`kappa = 3`, `q = (0, 2, -3)`. -/
theorem sharpJets_recurrence :
    Recurrence sharpJets
      (fun i => if i = 0 then 0 else if i = 1 then 2 else -3) 3 := by
  intro j
  show sharpJets (j + 3)
      = -((0 + (0 : Int) * sharpJets (j + 0)
          + 2 * sharpJets (j + 1)) + (-3) * sharpJets (j + 2))
  unfold sharpJets
  by_cases hj : j = 0
  · subst hj; decide
  · have h1 : ¬ (j + 3 = 0) := by omega
    have h3 : ¬ (j + 1 = 0) := by omega
    have h4 : ¬ (j + 2 = 0) := by omega
    by_cases hj0 : j + 0 = 0
    · omega
    · simp only [h1, h3, h4, hj0, if_false]
      have hpow : (2 : Int) ^ (j + 3) = 8 * 2 ^ j := by grind
      have hpow1 : (2 : Int) ^ (j + 1) = 2 * 2 ^ j := by grind
      have hpow2 : (2 : Int) ^ (j + 2) = 4 * 2 ^ j := by grind
      omega

/-- Onset `kappa - 1` is attained: sharpness family member
`p = 2`, onset 2, `kappa = 3`.  No smaller cutoff works in
general. -/
theorem onset_kappa_minus_one_attained :
    Recurrence sharpJets
        (fun i => if i = 0 then 0 else if i = 1 then 2 else -3) 3
      ∧ sharpJets 0 = 0 ∧ sharpJets 1 = 0 ∧ sharpJets 2 ≠ 0 :=
  ⟨sharpJets_recurrence, by decide, by decide, by decide⟩

/-! ### Vector annihilator to output recurrence; certificate fence -/

/-- Sum linearity for `sumTo` (readout step). -/
theorem sumTo_add (f g : Nat → Int) (k : Nat) :
    sumTo (fun i => f i + g i) k = sumTo f k + sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold sumTo; omega

theorem sumTo_smul (c : Int) (f : Nat → Int) (k : Nat) :
    sumTo (fun i => c * f i) k = c * sumTo f k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    unfold sumTo
    rw [ih]
    grind

theorem sumTo_congr {f g : Nat → Int} {k : Nat}
    (h : ∀ i, f i = g i) : sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold sumTo; rw [ih, h k]

/-- Vector annihilator implies output recurrence: lifted
sequence `z_j` in `Int × Int` satisfying the vector
relation componentwise, linear readout `O(x,y) = c1 x + c2 y`,
gives jets `b_j = O(z_j)` satisfying the same recurrence.
This is the certificate direction: annihilator checked on
`z_m`, jets read off. -/
theorem annihilator_readout_recurrence
    (z : Nat → Int × Int) (q : Nat → Int) (kappa : Nat)
    (c1 c2 : Int)
    (hz : ∀ j, z (j + kappa)
      = (-sumTo (fun i => q i * (z (j + i)).1) kappa,
         -sumTo (fun i => q i * (z (j + i)).2) kappa)) :
    Recurrence (fun j => c1 * (z j).1 + c2 * (z j).2) q kappa := by
  intro j
  have h := hz j
  have hsum : sumTo (fun i => q i
        * (c1 * (z (j + i)).1 + c2 * (z (j + i)).2)) kappa
      = c1 * sumTo (fun i => q i * (z (j + i)).1) kappa
        + c2 * sumTo (fun i => q i * (z (j + i)).2) kappa := by
    rw [← sumTo_smul, ← sumTo_smul, ← sumTo_add]
    congr 1
    funext i
    grind
  have h1 : (z (j + kappa)).1
      = -sumTo (fun i => q i * (z (j + i)).1) kappa :=
    congrArg Prod.fst h
  have h2 : (z (j + kappa)).2
      = -sumTo (fun i => q i * (z (j + i)).2) kappa :=
    congrArg Prod.snd h
  show c1 * (z (j + kappa)).1 + c2 * (z (j + kappa)).2 = _
  rw [h1, h2, hsum]
  grind

/-- Output recurrence does not certify the model:
zero readout jets satisfy every recurrence while the lifted
sequence `z_j = (1, 0)` satisfies no `kappa = 1`, `q_0 = 0`
annihilator.  Certificate must replay the vector relation. -/
theorem output_recurrence_not_certificate :
    Recurrence (fun _ => 0) (fun _ => 0) 1
      ∧ ¬ (∀ j : Nat, ((1 : Int), (0 : Int))
          = (-sumTo (fun _ => 0 * (1 : Int)) 1,
             -sumTo (fun _ => 0 * (0 : Int)) 1)) := by
  constructor
  · intro j; rfl
  · intro h
    have h0 := h 0
    injection h0 with h1 _
    have h1' : (1 : Int) = 0 := h1
    omega

/-! ### Dimension bound arithmetic: hockey-stick

`dim W_p = ∑_{r=0}^p binom(n+r-1, r) = binom(n+p, p)`.
Binomial defined by Pascal recursion (core-only). -/

/-- Binomial coefficient by Pascal recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

/-- Cumulative symmetric-power dimension sum. -/
def dimWSum (n : Nat) : Nat → Nat
  | 0 => binom (n - 1) 0
  | p + 1 => dimWSum n p + binom (n + p) (p + 1)

/-- Hockey-stick: for `n ≥ 1`,
`∑_{r=0}^p binom(n+r-1, r) = binom(n+p, p)`.
This is the `kappa ≤ binom(n+p,p)` bound's arithmetic;
`kappa = dim C_m ≤ dim W_p` itself is a Term. -/
theorem dimWSum_eq_binom (n : Nat) (hn : 1 ≤ n) :
    ∀ p, dimWSum n p = binom (n + p) p := by
  intro p
  induction p with
  | zero =>
    unfold dimWSum
    rw [binom_zero_right, binom_zero_right]
  | succ p ih =>
    unfold dimWSum
    rw [ih]
    have harg : n + (p + 1) = (n + p) + 1 := by omega
    rw [harg, binom_succ_succ, Nat.add_comm]

/-- Cor 5.17 bound instances, exact values:
`binom(d^2+2, 2)` at `d = 2` is 15; pair-defect cutoff
arithmetic, quantum identification priced. -/
theorem binom_pair_d2 : binom (2 * 2 + 2) 2 = 15 := by decide

/-- Onset cutoff from the dimension bound: onset
`≤ kappa - 1 ≤ binom(n+p,p) - 1` given supplied
`kappa ≤ binom(n+p,p)` and `1 ≤ kappa`. -/
theorem onset_cutoff_arithmetic (kappa n p onset : Nat)
    (h1 : 1 ≤ kappa) (hle : kappa ≤ binom (n + p) p)
    (hon : onset ≤ kappa - 1) :
    onset ≤ binom (n + p) p - 1 := by
  omega

end Aleph.Discovery.HigherCellOnset
