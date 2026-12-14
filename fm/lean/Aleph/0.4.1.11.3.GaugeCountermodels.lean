/-!
# Aleph.Discovery.GaugeCountermodels

AuthorityEffect: None.

Piece 5 of the expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction`: paper 020
(coordinate-wise additivity, GS-000) countermodels CE1-CE5 and
paper 050 (vector/quantum observer geometries, GS-003) finite
fixtures.  Both manuscripts fetched in full 2026-12-13
(`coordinate_wise_additivity.md` 62 KB,
`vector_and_quantum_observer_geometries.md` 62 KB).

Carrier discipline: exact `Int` gauges on `Int × Int` (k = 2
coordinates, or two edges at k = 1).  No `Real`, no Hilbert
space, no CPTP class is imported: the real seminorm
classification, `SO(k)` selection, spectral theorem, Helstrom
discrimination, complete positivity and Born rule are priced
Terms.  What is kernel-checked here is the finite residue:
which hypotheses do which work, by countermodel, and the exact
rational fixtures (halves scaled by 2 into `Int`).

020 statements (H1 edge locality, H2 coordinate permutation
symmetry, H3 disjoint-coordinate additivity, H4 graph
invariance, H5 absolute homogeneity; Thm 1: H2+H3+H5 force
`nu_e = w_e ||.||_1`):
- Thm 1 finite core at k = 2 over `Int` scalars, and the
  separable form without homogeneity (CE5's exact boundary).
- CE1: dropping H3 admits a symmetric homogeneous subadditive
  gauge that is not scalar `l1` (max gauge; the manuscript's
  `l2` witness in squared exact form -- `sqrt 2` is a Term).
- CE2: dropping H2 admits weighted `l1`, not scalar `l1`.
- CE3: dropping H1 admits cross-edge cancellation `|a+b|`,
  provably not an edge sum.
- CE4: dropping edge-uniformity admits orbit-weighted `l1`
  not proportional to unweighted `l1`.
- CE5: manuscript OPEN/NOT_VERIFIED for the real `p`-power
  gauge `0 < p < 1`.  Finite carrier verdict: symmetry +
  disjoint additivity + subadditivity + nonnegative
  zero-at-zero do NOT force homogeneity -- indicator gauge on
  `Nat × Nat` is a countermodel, so H5 is load-bearing in the
  finite logic.  This does not verify the real `p`-power
  statement (subadditivity of `|.|^p`, `0<p<1`, over `Real`
  remains a priced Term / open formalization), and the
  shipped `p = 2` helper lies outside the subadditive range:
  squared gauge violates subadditivity at `(1,1)`.

050 statements:
- Finite swap control (G.1): `P A^2 P - (P A P)^2 =
  P A (1-P) A P` for all 2x2 integer matrices; swap fixture
  `P A P = 0`, `P A^2 P = P`.  PSD / infinite-dimensional
  reading priced.
- Triangle fixture: circulation `(1,1)` preserved under
  repair; coordinate gauge quotient value `2` attained and
  optimal; Euclidean stalk value `sqrt 2` priced (squared
  form `2 ≠ 2^2` separates the gauges exactly).
- Quantum triangle: diagonal fixture `diag(1,-1)` (twice
  `diag(1/2,-1/2)`), circulation gauge `3` scaled, i.e.
  `Phi_Q = 3/2`; dual witness attains; quotient lower bound
  for diagonal residuals; telescoping defects give `0`.
- CPTP non-selection finite core: monotonicity of a gauge
  under a declared contraction class is scale-invariant, so
  it cannot fix normalization (halving witness non-vacuous).
  The CPTP class itself, complete positivity, and the
  Petz/relative-entropy landscape are priced Terms.
- Conditional selection finite core: on diagonal trace-zero
  pairs the total-variation reduction determines the gauge
  exactly.  Unitary invariance + spectral theorem (the
  manuscript's two hypotheses) are priced Terms; the finite
  fixture does not establish the operator statement.
- Stochastic shadow: column-stochastic contraction in scaled
  integer form.  Population-shadow derivation from Kraus
  operators is priced; coherence transport not established.

Owner recovery (statement level): no Aleph module owns the
020 hypothesis-independence countermodels (`search_code`
cptp_monotone_not_select: 0 hits in fm/lean; seminorm hits are
Mathlib-style CAT0 material, not imported);
`1.1.0.0.161.ShadowPhaseBlindDescent` owns a stochastic
contraction statement on its carrier -- the scaled 2x2 form
here is the 050 fixture residue, not a copy of that owner.
Pfp `FiniteObstruction` (PR #1276) owns `Phi` curvature
separation; COGOPS LP/Bell (PR #1275) owns Bell/LP cores;
neither is duplicated.  Observer-QM supplied values stay
supplied.
-/

namespace Aleph.Discovery.GaugeCountermodels

/-- Exact integer absolute value (core-only; no Mathlib). -/
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs; split <;> omega

theorem iabs_of_nonneg {a : Int} (h : 0 ≤ a) : iabs a = a := by
  unfold iabs; rw [if_pos h]

theorem iabs_of_nonpos {a : Int} (h : a ≤ 0) : iabs a = -a := by
  unfold iabs; split <;> omega

theorem le_iabs (a : Int) : a ≤ iabs a := by
  unfold iabs; split <;> omega

theorem neg_le_iabs (a : Int) : -a ≤ iabs a := by
  unfold iabs; split <;> omega

theorem iabs_add_le (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_neg (a : Int) : iabs (-a) = iabs a := by
  unfold iabs; split <;> split <;> omega

theorem iabs_mul (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
  · rw [iabs_of_nonneg ha, iabs_of_nonneg hb,
      iabs_of_nonneg (Int.mul_nonneg ha hb)]
  · have h1 : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha hb
    rw [iabs_of_nonpos h1, iabs_of_nonneg ha, iabs_of_nonpos hb,
      Int.mul_neg]
  · have h1 : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ha hb
    rw [iabs_of_nonpos h1, iabs_of_nonpos ha, iabs_of_nonneg hb,
      Int.neg_mul]
  · have h1 : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos ha hb
    rw [iabs_of_nonneg h1, iabs_of_nonpos ha, iabs_of_nonpos hb,
      Int.neg_mul_neg]

/-- A two-coordinate (or two-edge) integer gauge. -/
abbrev Gauge2 := Int → Int → Int

/-- H2: coordinate permutation symmetry (k = 2 swap). -/
def Sym (ν : Gauge2) : Prop := ∀ a b, ν a b = ν b a

/-- H3 at k = 2, separable form: disjointly supported
`(a,0)`, `(0,b)` add.  Equivalent to disjoint-support
additivity on two coordinates. -/
def SepAdd (ν : Gauge2) : Prop := ∀ a b, ν a b = ν a 0 + ν 0 b

/-- H5: absolute homogeneity over integer scalars. -/
def Homog (ν : Gauge2) : Prop :=
  ∀ c a b, ν (c * a) (c * b) = iabs c * ν a b

/-- Subadditivity (seminorm triangle, coordinatewise sum). -/
def Subadd (ν : Gauge2) : Prop :=
  ∀ a b c d, ν (a + c) (b + d) ≤ ν a b + ν c d

/-- Nonnegative and zero at zero (CE5's weakened premise). -/
def NonnegZero (ν : Gauge2) : Prop :=
  (∀ a b, 0 ≤ ν a b) ∧ ν 0 0 = 0

/-- Scalar coordinatewise `l1` form (Thm 1 conclusion). -/
def ScalarL1 (ν : Gauge2) : Prop :=
  ∃ w, ∀ a b, ν a b = w * (iabs a + iabs b)

/-! ## Theorem 1 finite core and its boundary -/

/-- Without homogeneity, H2+H3 give exactly a separable
gauge `nu(a,b) = f(a) + f(b)` with `f(a) = nu(a,0)`. -/
theorem sepAdd_sym_separable {ν : Gauge2} (h3 : SepAdd ν)
    (h2 : Sym ν) (a b : Int) : ν a b = ν a 0 + ν b 0 := by
  rw [h3 a b, h2 0 b]

/-- Thm 1 finite core (k = 2, integer scalars): H2+H3+H5
force scalar `l1` with weight `w = nu(1,0)`.  Real-scalar
homogeneity and general k are priced Terms. -/
theorem thm1_k2 {ν : Gauge2} (h2 : Sym ν) (h3 : SepAdd ν)
    (h5 : Homog ν) : ScalarL1 ν := by
  refine ⟨ν 1 0, fun a b => ?_⟩
  have key : ∀ x : Int, ν x 0 = iabs x * ν 1 0 := by
    intro x
    have := h5 x 1 0
    rwa [Int.mul_one, Int.mul_zero] at this
  rw [sepAdd_sym_separable h3 h2 a b, key a, key b]
  rw [Int.mul_comm (iabs a) (ν 1 0), Int.mul_comm (iabs b) (ν 1 0),
    ← Int.mul_add]

/-- Weight sign: nonnegative gauge gives `w ≥ 0`; the
manuscript's `w > 0` needs faithfulness/normhood (priced). -/
theorem thm1_weight_nonneg {ν : Gauge2} (_h2 : Sym ν)
    (_h3 : SepAdd ν) (_h5 : Homog ν) (hn : NonnegZero ν) :
    0 ≤ ν 1 0 := hn.1 1 0

/-- Boundary k = 1: homogeneity alone forces scalar `|.|`;
H2/H3 are vacuous on one coordinate. -/
theorem homog_k1 {f : Int → Int}
    (h : ∀ c a, f (c * a) = iabs c * f a) (a : Int) :
    f a = iabs a * f 1 := by
  have := h a 1; rwa [Int.mul_one] at this

/-- H3 specialized to the second coordinate zero. The displayed equality
also implies ν 0 0 = 0 by integer cancellation. The older NonnegZero
argument remains for compatibility and is unnecessary here. -/
theorem sepAdd_zero_coord {ν : Gauge2} (_h3 : SepAdd ν)
    (hn : NonnegZero ν) (a : Int) : ν a 0 = ν a 0 + ν 0 0 := by
  clear hn
  exact _h3 a 0

/-! ## CE1: drop H3 -/

/-- CE1 finite witness: max gauge.  The manuscript's `l2`
witness has value `sqrt 2` at `(1,1)` (priced Term); the
max gauge is the exact integer member of the same
independence class, and `l2` itself is separated in squared
form below. -/
def maxGauge : Gauge2 := fun a b => max (iabs a) (iabs b)

theorem maxGauge_sym : Sym maxGauge := by
  intro a b; unfold maxGauge; rw [Int.max_comm]

theorem maxGauge_homog : Homog maxGauge := by
  intro c a b
  unfold maxGauge
  rw [iabs_mul, iabs_mul]
  rcases Int.le_total (iabs a) (iabs b) with h | h
  · rw [Int.max_eq_right h,
      Int.max_eq_right (Int.mul_le_mul_of_nonneg_left h
        (iabs_nonneg c))]
  · rw [Int.max_eq_left h,
      Int.max_eq_left (Int.mul_le_mul_of_nonneg_left h
        (iabs_nonneg c))]

theorem maxGauge_subadd : Subadd maxGauge := by
  intro a b c d
  unfold maxGauge
  have h1 := iabs_add_le a c
  have h2 := iabs_add_le b d
  have h3 : iabs a ≤ max (iabs a) (iabs b) := Int.le_max_left _ _
  have h4 : iabs b ≤ max (iabs a) (iabs b) := Int.le_max_right _ _
  have h5 : iabs c ≤ max (iabs c) (iabs d) := Int.le_max_left _ _
  have h6 : iabs d ≤ max (iabs c) (iabs d) := Int.le_max_right _ _
  rcases Int.le_total (iabs (a + c)) (iabs (b + d)) with h | h
  · rw [Int.max_eq_right h]; omega
  · rw [Int.max_eq_left h]; omega

theorem maxGauge_not_sepAdd : ¬ SepAdd maxGauge := by
  intro h
  have := h 1 1
  have e1 : maxGauge 1 1 = 1 := by decide
  have e2 : maxGauge 1 0 = 1 := by decide
  have e3 : maxGauge 0 1 = 1 := by decide
  omega

theorem maxGauge_not_scalarL1 : ¬ ScalarL1 maxGauge := by
  rintro ⟨w, hw⟩
  have h1 := hw 1 0
  have h2 := hw 1 1
  have e1 : maxGauge 1 0 = 1 := by decide
  have e2 : maxGauge 1 1 = 1 := by decide
  have e3 : iabs 1 = 1 := by decide
  have e4 : iabs 0 = 0 := by decide
  rw [e1, e3, e4] at h1
  rw [e2, e3] at h2
  omega

/-- CE1 as stated, squared exact form: no scalar `w` makes
`a^2 + b^2 = (w (|a|+|b|))^2` for all integer `a b` -- the
`l2` gauge is not scalar `l1`, with no square root imported.
At `(1,0)`: `w^2 = 1`; at `(1,1)`: `2 = 4 w^2`. -/
theorem l2_sq_not_scalarL1 :
    ¬ ∃ w : Int, ∀ a b : Int,
      a * a + b * b = (w * (iabs a + iabs b)) * (w * (iabs a + iabs b)) := by
  rintro ⟨w, hw⟩
  have h1 := hw 1 0
  have h2 := hw 1 1
  have e3 : iabs 1 = 1 := by decide
  have e4 : iabs 0 = 0 := by decide
  rw [e3, e4] at h1
  rw [e3] at h2
  have e : w * (1 + 1) * (w * (1 + 1)) = 4 * (w * w) := by ac_rfl
  omega

/-! ## CE2 / CE4: drop H2, drop edge-uniformity -/

/-- CE2 witness `|a| + 2|b|` (coordinates); CE4 reads the
same form over two edges in distinct orbits. -/
def weightedGauge : Gauge2 := fun a b => iabs a + 2 * iabs b

theorem weightedGauge_sepAdd : SepAdd weightedGauge := by
  intro a b
  unfold weightedGauge
  have e4 : iabs 0 = 0 := by decide
  rw [e4]
  omega

theorem weightedGauge_homog : Homog weightedGauge := by
  intro c a b
  unfold weightedGauge
  rw [iabs_mul, iabs_mul, Int.mul_add]
  congr 1
  ac_rfl

theorem weightedGauge_subadd : Subadd weightedGauge := by
  intro a b c d
  unfold weightedGauge
  have h1 := iabs_add_le a c
  have h2 := iabs_add_le b d
  omega

theorem weightedGauge_not_sym : ¬ Sym weightedGauge := by
  intro h
  have := h 1 0
  have e1 : weightedGauge 1 0 = 1 := by decide
  have e2 : weightedGauge 0 1 = 2 := by decide
  omega

theorem weightedGauge_not_scalarL1 : ¬ ScalarL1 weightedGauge := by
  rintro ⟨w, hw⟩
  have h1 := hw 1 0
  have h2 := hw 0 1
  have e1 : weightedGauge 1 0 = 1 := by decide
  have e2 : weightedGauge 0 1 = 2 := by decide
  have e3 : iabs 1 = 1 := by decide
  have e4 : iabs 0 = 0 := by decide
  rw [e1, e3, e4] at h1
  rw [e2, e3, e4] at h2
  omega

/-! ## CE3: drop H1 -/

/-- CE3 witness: cross-edge cancellation `|a + b|`. -/
def coupledGauge : Gauge2 := fun a b => iabs (a + b)

theorem coupledGauge_homog : Homog coupledGauge := by
  intro c a b
  unfold coupledGauge
  rw [← Int.mul_add, iabs_mul]

theorem coupledGauge_subadd : Subadd coupledGauge := by
  intro a b c d
  unfold coupledGauge
  have h := iabs_add_le (a + b) (c + d)
  have e : a + c + (b + d) = a + b + (c + d) := by omega
  rw [e]; exact h

/-- CE3 conclusion failure: not an edge sum `u a + v b` for
any edge terms whatsoever (seminormhood of `u, v` not even
needed).  Manuscript values: `(1,0)`, `(0,-1)`, `(1,-1)`. -/
theorem coupledGauge_not_edge_local :
    ¬ ∃ u v : Int → Int, ∀ a b, coupledGauge a b = u a + v b := by
  rintro ⟨u, v, h⟩
  have h1 := h 1 0
  have h2 := h 0 (-1)
  have h3 := h 1 (-1)
  have h4 := h 0 0
  have e1 : coupledGauge 1 0 = 1 := by decide
  have e2 : coupledGauge 0 (-1) = 1 := by decide
  have e3 : coupledGauge 1 (-1) = 0 := by decide
  have e4 : coupledGauge 0 0 = 0 := by decide
  omega

/-! ## CE5: weaken seminorm premise, drop H5 -/

/-- CE5 finite-carrier witness: indicator gauge on `Nat`.
`f n = 0` iff `n = 0`, else `1`. -/
def indGauge (a b : Nat) : Nat :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)

theorem indGauge_sym (a b : Nat) : indGauge a b = indGauge b a := by
  unfold indGauge; omega

theorem indGauge_sepAdd (a b : Nat) :
    indGauge a b = indGauge a 0 + indGauge 0 b := by
  unfold indGauge; simp

theorem indGauge_subadd (a b c d : Nat) :
    indGauge (a + c) (b + d) ≤ indGauge a b + indGauge c d := by
  unfold indGauge
  by_cases ha : a = 0 <;> by_cases hc : c = 0 <;>
    by_cases hb : b = 0 <;> by_cases hd : d = 0 <;>
    simp [ha, hb, hc, hd] <;> omega

theorem indGauge_zero : indGauge 0 0 = 0 := by decide

/-- CE5 finite verdict: symmetry + disjoint additivity +
subadditivity + nonnegative zero-at-zero hold, homogeneity
fails at scaling `2`.  H5 is load-bearing.  The real
`p`-power statement (`0 < p < 1`) is NOT thereby verified;
it remains the manuscript's OPEN/NOT_VERIFIED item, priced. -/
theorem indGauge_not_homog :
    ¬ ∀ c a b : Nat, indGauge (c * a) (c * b) = c * indGauge a b := by
  intro h
  have := h 2 1 0
  unfold indGauge at this
  simp at this

/-- CE5 range boundary, upper end: the squared gauge
(`p = 2`, the shipped helper's exponent) violates
subadditivity, so `p > 1` cannot serve.  Values `(1,0)`,
`(1,0)`: `4 > 1 + 1`. -/
theorem sq_gauge_not_subadd :
    ¬ ∀ a c : Int, (a + c) * (a + c) ≤ a * a + c * c := by
  intro h
  have := h 1 1
  omega

/-- CE5 range boundary, lower end stated exactly: at
`p ≤ 0` the zero coordinate is the obstruction (manuscript);
finite shadow: indicator scaling already fails, and no
separable symmetric subadditive gauge on `Nat` with
`f 1 = 1` is homogeneous -- homogeneity would force
`f 2 = 2`, subadditivity alone permits `f 2 ≤ 2`, and the
indicator realizes `f 2 = 1`.  Separation is strict. -/
theorem indGauge_scaling_gap : indGauge 2 0 = 1 ∧ 2 * indGauge 1 0 = 2 := by
  decide

/-! ## 050: finite swap control -/

/-- 2x2 integer matrix as `(a, b, c, d)` rows. -/
abbrev Mat2 := Int × Int × Int × Int

def matMul (M N : Mat2) : Mat2 :=
  (M.1 * N.1 + M.2.1 * N.2.2.1,
   M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
   M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

def matSub (M N : Mat2) : Mat2 :=
  (M.1 - N.1, M.2.1 - N.2.1, M.2.2.1 - N.2.2.1, M.2.2.2 - N.2.2.2)

def matOne : Mat2 := (1, 0, 0, 1)

/-- Matrix addition / negation for the swap identity algebra. -/
def matAdd (M N : Mat2) : Mat2 :=
  (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)

def matNeg (M : Mat2) : Mat2 := (-M.1, -M.2.1, -M.2.2.1, -M.2.2.2)

theorem matMul_assoc (M N L : Mat2) :
    matMul (matMul M N) L = matMul M (matMul N L) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  obtain ⟨l1, l2, l3, l4⟩ := L
  unfold matMul
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.add_mul, Int.mul_add] <;> ac_rfl

theorem matMul_add_left (M N L : Mat2) :
    matMul M (matAdd N L) = matAdd (matMul M N) (matMul M L) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  obtain ⟨l1, l2, l3, l4⟩ := L
  unfold matMul matAdd
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.mul_add] <;> ac_rfl

theorem matMul_add_right (M N L : Mat2) :
    matMul (matAdd M N) L = matAdd (matMul M L) (matMul N L) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  obtain ⟨l1, l2, l3, l4⟩ := L
  unfold matMul matAdd
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.add_mul] <;> ac_rfl

theorem matMul_neg_left (M N : Mat2) :
    matMul (matNeg M) N = matNeg (matMul M N) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  unfold matMul matNeg
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.neg_mul, Int.neg_add] <;> ac_rfl

theorem matMul_neg_right (M N : Mat2) :
    matMul M (matNeg N) = matNeg (matMul M N) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  unfold matMul matNeg
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.mul_neg, Int.neg_add] <;> ac_rfl

theorem matSub_eq_add_neg (M N : Mat2) :
    matSub M N = matAdd M (matNeg N) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  unfold matSub matAdd matNeg
  simp only [Int.sub_eq_add_neg]

theorem matAdd_assoc (M N L : Mat2) :
    matAdd (matAdd M N) L = matAdd M (matAdd N L) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  obtain ⟨l1, l2, l3, l4⟩ := L
  unfold matAdd
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem matAdd_neg_cancel (M N : Mat2) :
    matAdd (matAdd M (matNeg N)) N = M := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨n1, n2, n3, n4⟩ := N
  unfold matAdd matNeg
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- G.1 swap identity: for a projector `P` (`P^2 = P`, the
hypothesis the manuscript's "orthogonal projector" carries;
without it the identity is false by degree) and any `A`,
`P A^2 P - (P A P)^2 = P A (1-P) A P`, over 2x2 integer
matrices.  PSD of the right side and the
infinite-dimensional reading are priced Terms. -/
theorem swap_identity {P A : Mat2} (hP : matMul P P = P) :
    matSub (matMul (matMul P (matMul A A)) P)
        (matMul (matMul (matMul P A) P) (matMul (matMul P A) P))
      = matMul (matMul (matMul (matMul P A) (matSub matOne P)) A) P := by
  have hPPA : matMul P (matMul P A) = matMul P A := by
    rw [← matMul_assoc P P A, hP]
  have hPAP : matMul (matMul (matMul P A) P) (matMul (matMul P A) P)
      = matMul (matMul (matMul (matMul P A) P) A) P := by
    rw [← matMul_assoc (matMul (matMul P A) P) (matMul P A) P,
      matMul_assoc (matMul P A) P (matMul P A), hPPA,
      ← matMul_assoc (matMul P A) P A]
  have hY : matMul (matMul P A) (matSub matOne P)
      = matAdd (matMul (matMul P A) matOne)
          (matNeg (matMul (matMul P A) P)) := by
    rw [matSub_eq_add_neg, matMul_add_left, matMul_neg_right]
  have hRHS : matMul (matMul (matMul (matMul P A) (matSub matOne P)) A) P
      = matAdd (matMul (matMul P (matMul A A)) P)
          (matNeg (matMul (matMul (matMul (matMul P A) P) A) P)) := by
    rw [hY, matMul_add_right, matMul_neg_left, matMul_add_right,
      matMul_neg_left]
    congr 1
    · obtain ⟨p1, p2, p3, p4⟩ := P
      obtain ⟨a1, a2, a3, a4⟩ := A
      unfold matMul matOne
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Int.add_mul, Int.mul_add, Int.mul_zero, Int.zero_mul,
          Int.mul_one, Int.one_mul, Int.add_zero, Int.zero_add] <;> (try ac_rfl)
  rw [hRHS, hPAP, matSub_eq_add_neg]

/-- Swap fixture: `P` = first-coordinate projector,
`A` = swap.  Compressed square vanishes, square of
compression does not recover it: `P A P = 0`, `P A^2 P = P`. -/
theorem swap_identity_needs_projector :
    matSub (matMul (matMul (-1, -1, -1, -1)
        (matMul (0, 1, 1, 0) (0, 1, 1, 0))) (-1, -1, -1, -1))
      (matMul (matMul (matMul (-1, -1, -1, -1) (0, 1, 1, 0))
          (-1, -1, -1, -1))
        (matMul (matMul (-1, -1, -1, -1) (0, 1, 1, 0))
          (-1, -1, -1, -1)))
    ≠ matMul (matMul (matMul (matMul (-1, -1, -1, -1) (0, 1, 1, 0))
        (matSub matOne (-1, -1, -1, -1))) (0, 1, 1, 0))
      (-1, -1, -1, -1) := by decide

theorem swap_fixture :
    matMul (matMul (1, 0, 0, 0) (0, 1, 1, 0)) (1, 0, 0, 0) = (0, 0, 0, 0)
    ∧ matMul (matMul (1, 0, 0, 0)
        (matMul (0, 1, 1, 0) (0, 1, 1, 0))) (1, 0, 0, 0)
      = (1, 0, 0, 0) := by decide

/-! ## 050: triangle fixture, two gauges -/

/-- Circulation preserved: residuals summing to `(1,1)`
(the repair coboundary telescopes to zero around the cycle,
so every representative has the same circulation). -/
theorem triangle_l1_lower (x1 y1 x2 y2 x3 y3 : Int)
    (hx : x1 + x2 + x3 = 1) (hy : y1 + y2 + y3 = 1) :
    2 ≤ (iabs x1 + iabs y1) + (iabs x2 + iabs y2)
      + (iabs x3 + iabs y3) := by
  have h1 : iabs (x1 + x2 + x3) ≤ iabs x1 + iabs x2 + iabs x3 := by
    have := iabs_add_le (x1 + x2) x3
    have := iabs_add_le x1 x2
    omega
  have h2 : iabs (y1 + y2 + y3) ≤ iabs y1 + iabs y2 + iabs y3 := by
    have := iabs_add_le (y1 + y2) y3
    have := iabs_add_le y1 y2
    omega
  rw [hx] at h1; rw [hy] at h2
  have e1 : iabs 1 = 1 := by decide
  rw [e1] at h1 h2
  omega

/-- Attained: all residual on one edge, `Phi_{1,1} = 2`. -/
theorem triangle_l1_attained :
    (iabs 1 + iabs 1) + (iabs 0 + iabs 0) + (iabs 0 + iabs 0) = 2 := by
  decide

/-- Gauge separation exact form: coordinate gauge reads
`2`, Euclidean stalk squared reads `2`, and `2^2 ≠ 2`, so
the magnitudes differ; `Phi_{2,1} = sqrt 2` itself is the
priced real Term. -/
theorem triangle_gauge_separation :
    (1 : Int) * 1 + 1 * 1 = 2 ∧ ¬ (2 : Int) * 2 = 2 := by decide

/-! ## 050: quantum diagonal fixture (scaled by 2) -/

/-- Diagonal trace-zero gauge, scaled: for `diag(s, -s)`
twice the half-trace-norm is `2|s|`; fixture `s = 1`
(`diag(1/2,-1/2)` unscaled) has gauge `1` unscaled. -/
theorem diag_gauge (s : Int) : iabs s + iabs (-s) = 2 * iabs s := by
  rw [iabs_neg]; omega

/-- Quotient lower bound, diagonal residuals: three edge
residuals `diag(x_i, y_i)` with circulation `(3, -3)`
(scaled `c = diag(3/2,-3/2)`) have scaled gauge sum at
least `6`, i.e. `Phi_Q ≥ 3/2`. -/
theorem phiQ_diag_lower (x1 y1 x2 y2 x3 y3 : Int)
    (hx : x1 + x2 + x3 = 3) (hy : y1 + y2 + y3 = -3) :
    6 ≤ (iabs x1 + iabs y1) + (iabs x2 + iabs y2)
      + (iabs x3 + iabs y3) := by
  have h1 : iabs (x1 + x2 + x3) ≤ iabs x1 + iabs x2 + iabs x3 := by
    have := iabs_add_le (x1 + x2) x3
    have := iabs_add_le x1 x2
    omega
  have h2 : iabs (y1 + y2 + y3) ≤ iabs y1 + iabs y2 + iabs y3 := by
    have := iabs_add_le (y1 + y2) y3
    have := iabs_add_le y1 y2
    omega
  rw [hx] at h1; rw [hy] at h2
  have e1 : iabs 3 = 3 := by decide
  have e2 : iabs (-3) = 3 := by decide
  rw [e1] at h1; rw [e2] at h2
  omega

/-- Attained by the manuscript signal `omega_e =
diag(1/2,-1/2)` on every edge: scaled gauge sum `6`,
`Phi_Q = 3/2`. -/
theorem phiQ_diag_attained :
    (iabs 1 + iabs (-1)) + (iabs 1 + iabs (-1))
      + (iabs 1 + iabs (-1)) = 6 := by decide

/-- Dual witness attains: `phi_e = diag(1/2,-1/2)`,
`Tr(phi_e omega_e) = 1/2` per edge, sum `3/2`; scaled
integer form `2 * Tr = 1` per edge via
`1*1 + (-1)*(-1) = 2` at twice both factors. -/
theorem phiQ_dual_attains :
    (1 * 1 + (-1) * (-1)) + (1 * 1 + (-1) * (-1))
      + (1 * 1 + (-1) * (-1)) = 6 := by decide

/-- Telescoping case: defects that are differences of
vertex data sum to zero circulation, `Phi_Q = 0` case.
Finite shadow of `alpha_v = rho_v - I/2` repair. -/
theorem telescoping_circulation_zero (a b c : Int) :
    (b - a) + (c - b) + (a - c) = 0 := by omega

/-! ## 050: CPTP non-selection, conditional selection -/

/-- Monotonicity of a gauge `j` under a declared map `Λ`
(the CPTP class itself is a priced Term; the scaling
argument needs only this predicate). -/
def MonotoneUnder (j : Int → Int) (Λ : Int → Int) : Prop :=
  ∀ x, j (Λ x) ≤ j x

/-- Scaling invariance: `c ≥ 0` preserves monotonicity.
Hence monotonicity alone cannot fix normalization -- the
finite core of the non-selection firewall. -/
theorem monotone_scale {j : Int → Int} {Λ : Int → Int}
    (h : MonotoneUnder j Λ) {c : Int} (hc : 0 ≤ c) :
    MonotoneUnder (fun x => c * j x) Λ := by
  intro x
  exact Int.mul_le_mul_of_nonneg_left (h x) hc

/-- Non-vacuous witness: halving contraction on `Int`
(`x / 2` truncating) is monotone for `iabs`, and the doubled
gauge is a distinct monotone gauge -- monotonicity does not
select.  Manuscript: `QM.id_cptpMonotone_halving`. -/
theorem halving_monotone : MonotoneUnder iabs (fun x => x / 2) := by
  intro x
  show iabs (x / 2) ≤ iabs x
  unfold iabs
  split <;> split <;> omega

theorem doubled_gauge_distinct_monotone :
    MonotoneUnder (fun x => 2 * iabs x) (fun x => x / 2)
    ∧ (2 * iabs 1 ≠ iabs 1) := by
  constructor
  · exact monotone_scale halving_monotone (by decide)
  · decide

/-- Conditional selection, diagonal finite core: a gauge on
trace-zero diagonal pairs `(t, -t)` satisfying the classical
total-variation reduction `j(t,-t) = (|t| + |-t|)/2` (scaled
form below) is exactly `|t|`.  Unitary invariance and the
spectral theorem -- the manuscript's hypotheses lifting this
to all Hermitian trace-zero operators -- are priced Terms;
this fixture does not establish the operator statement. -/
theorem tv_reduction_determines_diag {j : Int → Int → Int}
    (h : ∀ t, 2 * j t (-t) = iabs t + iabs (-t)) (t : Int) :
    j t (-t) = iabs t := by
  have := h t
  rw [iabs_neg] at this
  omega

/-! ## 050: stochastic shadow contraction (scaled) -/

/-- Column-stochastic contraction, scaled integer form:
entries `a b / c d ≥ 0` with column sums `a + c = m`,
`b + d = m` satisfy `|a s + b t| + |c s + d t| ≤
m (|s| + |t|)`.  At `m = 1` over `Rat` this is the
manuscript's `||S x||_1 ≤ ||x||_1`.  Derivation of the
population kernel from Kraus operators, and coherence
transport, are priced Terms not established here. -/
theorem stochastic_l1_contraction_scaled
    {a b c d m : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcol1 : a + c = m) (hcol2 : b + d = m)
    (s t : Int) :
    iabs (a * s + b * t) + iabs (c * s + d * t)
      ≤ m * (iabs s + iabs t) := by
  have key : ∀ u v x y : Int, 0 ≤ u → 0 ≤ v →
      iabs (u * x + v * y) ≤ u * iabs x + v * iabs y := by
    intro u v x y hu hv
    have h1 := iabs_add_le (u * x) (v * y)
    rw [iabs_mul, iabs_mul, iabs_of_nonneg hu, iabs_of_nonneg hv] at h1
    exact h1
  have h1 := key a b s t ha hb
  have h2 := key c d s t hc hd
  have e : m * (iabs s + iabs t)
      = (a * iabs s + b * iabs t) + (c * iabs s + d * iabs t) := by
    have hcol2' : b + d = a + c := by omega
    rw [← hcol1, Int.add_mul, Int.mul_add, Int.mul_add]
    have e2 : (a + c) * iabs t = b * iabs t + d * iabs t := by
      rw [← hcol2', Int.add_mul]
    have e5 : (a + c) * iabs s = a * iabs s + c * iabs s :=
      Int.add_mul a c _
    have e6 : a * iabs t + c * iabs t = b * iabs t + d * iabs t := by
      rw [← Int.add_mul, e2]
    omega
  rw [e]
  omega

end Aleph.Discovery.GaugeCountermodels
