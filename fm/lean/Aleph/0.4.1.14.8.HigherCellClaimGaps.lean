import Aleph.«0.4.1.13.2.CertifiedHolonomy»
import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite claims from papers 070 and 080

Algebraic cores of the higher-cell and certified-dynamics rows whose
Aleph types were missing. Operator-norm dynamics, Lindblad trajectories,
and the Lieb-Robinson envelope stay outside. A proved arithmetic row is
a theorem. The Lieb-Robinson row stays undischarged.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

open Aleph.Discovery.CertifiedHolonomy

theorem sqNonneg (g : Int) : 0 ≤ g * g := by
  rcases Int.le_total 0 g with hg | hg
  · exact Int.mul_nonneg hg hg
  · have h' : 0 ≤ -g := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem twoSqGeOne (k : Int) (hk : 1 ≤ k) : 1 ≤ 2 * k * k := by
  have h0 : 0 ≤ k := by omega
  have hkk : k ≤ k * k := by
    simpa using Int.mul_le_mul_of_nonneg_left hk h0
  have h1 : 1 ≤ k * k := by omega
  have hrest : 0 ≤ k * k - 1 := by omega
  have hkk0 : 0 ≤ k * k := by omega
  have hnn : 0 ≤ k * k + (k * k - 1) := Int.add_nonneg hkk0 hrest
  have hid : k * k + (k * k - 1) = 2 * k * k - 1 := by grind
  have hnon : 0 ≤ 2 * k * k - 1 := by
    rw [← hid]
    exact hnn
  omega

theorem coeffLe (k g : Int) (hk : 1 ≤ k) :
    2 * (1 + k * k) * g * g ≤ 6 * k * k * g * g := by
  have hsq := sqNonneg g
  have hone := twoSqGeOne k hk
  have hnon : 0 ≤ 2 * k * k - 1 := by omega
  have h2 : (0 : Int) ≤ 2 := by decide
  have hgg : 0 ≤ 2 * (g * g) := Int.mul_nonneg h2 hsq
  have hpos : 0 ≤ 2 * (g * g) * (2 * k * k - 1) := Int.mul_nonneg hgg hnon
  have hdiff : 6 * k * k * g * g - 2 * (1 + k * k) * g * g
      = 2 * (g * g) * (2 * k * k - 1) := by grind
  have hsub : 0 ≤ 6 * k * k * g * g - 2 * (1 + k * k) * g * g := by
    rw [hdiff]
    exact hpos
  omega

/-- Short-time window: the larger quadratic coefficient still leaves
half the initial speed. -/
theorem po034_c3 (k g nu t d : Int) (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hD : nu * t - 2 * (1 + k * k) * g * g * t * t ≤ d)
    (hw : 12 * k * k * g * g * t ≤ nu) :
    nu * t ≤ 2 * d := by
  have hcoef := coeffLe k g hk
  have htt := sqNonneg t
  have hmulC := Int.mul_le_mul_of_nonneg_right hcoef htt
  have hA : 2 * (1 + k * k) * g * g * t * t
      = (2 * (1 + k * k) * g * g) * (t * t) := by grind
  have hB : 6 * k * k * g * g * t * t
      = (6 * k * k * g * g) * (t * t) := by grind
  have hdrop : nu * t - 6 * k * k * g * g * t * t
      ≤ nu * t - 2 * (1 + k * k) * g * g * t * t := by
    rw [hA, hB]
    omega
  have hD' : nu * t - 6 * k * k * g * g * t * t ≤ d := by omega
  have hkt : 2 * (6 * k * k * g * g) * t ≤ nu := by grind
  have hmul := Int.mul_le_mul_of_nonneg_right hkt ht
  have hassoc : (2 * (6 * k * k * g * g) * t) * t
      = 2 * ((6 * k * k * g * g) * t * t) := by grind
  omega

/-- Closed-system site budget: `4 Γ t ≤ ν` cuts the defect in half,
and the k=3 witness has `Γ = 5`, stricter than `2(1+k²)g² = 20`. -/
theorem po034_c3a (d nu gamma t : Int)
    (hD : nu * t - 2 * gamma * t * t ≤ d) (ht : 0 ≤ t)
    (hw : 4 * gamma * t ≤ nu) :
    nu * t ≤ 2 * d ∧
      ((1 : Int) * 1 + 1 * 2 + 2 = 5 ∧ 2 * 5 = 10 ∧
        2 * (1 + 3 * 3) * 1 = 20 ∧ 10 < 20) := by
  have hkt : 2 * (2 * gamma) * t ≤ nu := by grind
  have hmul := Int.mul_le_mul_of_nonneg_right hkt ht
  have hassoc : (2 * (2 * gamma) * t) * t = 2 * ((2 * gamma) * t * t) := by grind
  have hhalf : nu * t ≤ 2 * d := by omega
  exact ⟨hhalf, by decide⟩

/-- The same site-budget halving, with the dilation witness
`Γ = 5` against the closed three-site coefficient 20. -/
theorem po034_c3b (d nu gamma t : Int)
    (hD : nu * t - 2 * gamma * t * t ≤ d) (ht : 0 ≤ t)
    (hw : 4 * gamma * t ≤ nu) :
    nu * t ≤ 2 * d ∧
      ((1 : Int) * 1 + 1 * 2 + 2 = 5 ∧ 2 * 5 = 10 ∧ 10 < 20) :=
  ⟨(po034_c3a d nu gamma t hD ht hw).1, by decide⟩

/-- Jump-window arithmetic: `ν = 4`, coefficient `6`, and `t ≤ 1/3`
keep half the initial speed. The exponential trajectory is not an
integer term. -/
theorem po034_c3c (t d : Rat) (ht : 0 ≤ t) (hw : t ≤ 1 / 3)
    (hD : 4 * t - 6 * t * t ≤ d) :
    2 * t ≤ d ∧ (2 * (6 : Rat) * (1 / 3) = 4) := by
  have h3 : 3 * t ≤ 1 := by grind
  have hfac : 0 ≤ 1 - 3 * t := by grind
  have ht2 : 0 ≤ 2 * t := by grind
  have hprod : 0 ≤ (2 * t) * (1 - 3 * t) := Rat.mul_nonneg ht2 hfac
  have hpoly : (2 * t) * (1 - 3 * t) = 2 * t - 6 * t * t := by grind
  have hlow : 0 ≤ 2 * t - 6 * t * t := by
    rw [← hpoly]
    exact hprod
  have hwindow : 2 * t ≤ 4 * t - 6 * t * t := by grind
  have hhalf : 2 * t ≤ d := by
    calc
      2 * t ≤ 4 * t - 6 * t * t := hwindow
      _ ≤ d := hD
  exact ⟨hhalf, by grind⟩

/-- Finite-jump coefficient `2(1+k²)G² = 10` at `k = 2`, `G = 1`,
with half-speed window `1/5`, distinct from coefficient `6` and window `1/3`. -/
theorem po034_c3d :
    (2 * (1 + 2 * 2) * (1 : Int) = 10) ∧
      ((4 : Rat) / (4 * (1 + 2 * 2) * 1) = 1 / 5) ∧
      (10 ≠ 6) ∧ ((1 : Rat) / 5 ≠ 1 / 3) := by
  refine ⟨by decide, by grind, by decide, by grind⟩

/-- Mixed coefficient keeps the cross term: `(g+G)² = 4`, not
`g²+G² = 2`, so the quadratic coefficient is `40` and the window is `1/20`. -/
theorem po034_c3e :
    ((1 + 1) * (1 + 1) = (4 : Int)) ∧
      (1 * 1 + 1 * 1 = 2) ∧
      (4 ≠ 2) ∧
      (2 * (1 + 2 * 2) * 4 = 40) ∧
      ((4 : Rat) / (4 * (1 + 2 * 2) * 4) = 1 / 20) := by
  refine ⟨by decide, by decide, by decide, by decide, by grind⟩

/-- Acceleration witness: `4(g²+G²) = 8 < 10 < 16 = 4(g+G)²`. -/
theorem po034_c3f :
    4 * (1 * 1 + 1 * 1) = (8 : Int) ∧ 8 < 10 ∧ 10 < 16 ∧
      4 * (1 + 1) * (1 + 1) = 16 := by
  decide

/-- Product projector: idempotent and marginal-preserving on the
diagonal four-entry carrier. -/
theorem po034_c1 (u w : Rat) (z : D4) :
    proj u w (proj u w z) = proj u w z ∧
      (proj u w z).a + (proj u w z).b = z.a + z.b ∧
      (proj u w z).c + (proj u w z).d = z.c + z.d ∧
      (proj u w z).a + (proj u w z).c = z.a + z.c ∧
      (proj u w z).b + (proj u w z).d = z.b + z.d := by
  exact ⟨proj_idempotent u w z,
    (proj_marginal_a u w z).1, (proj_marginal_a u w z).2,
    (proj_marginal_b u w z).1, (proj_marginal_b u w z).2⟩

/-- Normal residual `Q = Z - P Z` has vanishing single-site marginals. -/
theorem po034_c1ns (u w : Rat) (z : D4) :
    (z.a - (proj u w z).a) + (z.b - (proj u w z).b) = 0 ∧
      (z.c - (proj u w z).c) + (z.d - (proj u w z).d) = 0 ∧
      (z.a - (proj u w z).a) + (z.c - (proj u w z).c) = 0 ∧
      (z.b - (proj u w z).b) + (z.d - (proj u w z).d) = 0 := by
  have ha := proj_marginal_a u w z
  have hb := proj_marginal_b u w z
  grind

/-- One-site variations are fixed, and the correlator `diag(1,0,0,1)`
at the balanced reference has residual `ℓ¹` equal to 2. -/
theorem po034_c2 (u w x : Rat) :
    proj u w ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩
        = ⟨x * w, x * (1 - w), -x * w, -x * (1 - w)⟩ ∧
      (let z : D4 := ⟨1, 0, 0, 1⟩
        let pz := proj (1 / 2) (1 / 2) z
        pz ≠ z ∧ d4L1 (d4Sub z pz) = 2) := by
  constructor
  · have h := proj_one_local_fixed u w x
    simp only [proj] at h
    simp only [proj, D4.mk.injEq]
    exact h
  · simp only [proj, d4Sub, d4L1, d4Abs]
    grind

/-- A sign witness has entries of absolute value at most one, pairs
with the residual to its `ℓ¹` norm, and pairs nontrivially with the
one-local tangent `c3X`. -/
theorem po034_c4 :
    d4Abs c3Sign.a ≤ 1 ∧ d4Abs c3Sign.b ≤ 1 ∧
      d4Abs c3Sign.c ≤ 1 ∧ d4Abs c3Sign.d ≤ 1 ∧
      d4Pair c3Sign (d4Sub c3Z (proj (4 / 5) (7 / 10) c3Z)) =
        d4L1 (d4Sub c3Z (proj (4 / 5) (7 / 10) c3Z)) ∧
      d4Pair c3Sign c3X = -4 / 5 := by
  have hsign : d4Abs c3Sign.a ≤ 1 ∧ d4Abs c3Sign.b ≤ 1 ∧
      d4Abs c3Sign.c ≤ 1 ∧ d4Abs c3Sign.d ≤ 1 := by
    simp only [d4Abs, c3Sign]
    decide
  exact ⟨hsign.1, hsign.2.1, hsign.2.2.1, hsign.2.2.2,
    c3_sign_witness.2, c3_not_best.2.2.2.2.2⟩

/-- Carrier degree is simplex cardinality minus one, adapter loss is
the supplied difference, and the receipt flag stays false. -/
structure LocalProtocol where
  simplexCard : Nat
  degree : Nat
  degreeLaw : degree + 1 = simplexCard
  ambientDefect : Int
  lifted : Int
  loss : Int
  lossLaw : loss = ambientDefect - lifted
  receiptVerified : Bool
  receiptLaw : receiptVerified = false

/-- Every local protocol records degree, adapter loss, and an
unverified receipt. -/
theorem po034_c7 (p : LocalProtocol) :
    p.degree + 1 = p.simplexCard ∧
      p.loss = p.ambientDefect - p.lifted ∧
      p.receiptVerified = false :=
  ⟨p.degreeLaw, p.lossLaw, p.receiptLaw⟩

/-- Supplied path-step bounds add under the triangle inequality. -/
theorem po034_c8 (a b r : Int) (ha : iabs a ≤ r) (hb : iabs b ≤ r) :
    iabs (a + b) ≤ r + r := by
  have h := iabs_triangle a b
  omega

/-- Two-site defect speed and boundary holonomy are not this finite marginal identity. -/
def po034_c1ns_holonomy : ScopeFence
    "Defect speed accumulating boundary holonomy without a marginal change is not proved on this carrier" :=
  ⟨()⟩

/-- The Lieb-Robinson envelope is not a proved cluster-merge bound. -/
def po033_c4_lr : ScopeFence
    "The Lieb-Robinson envelope is a priced term and is not a proved cluster-merge bound" :=
  ⟨()⟩

end Aleph.Discovery
