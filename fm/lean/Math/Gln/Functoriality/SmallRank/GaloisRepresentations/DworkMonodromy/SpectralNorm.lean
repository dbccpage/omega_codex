import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.LaurentExpansion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.PoleOfTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.Uniformizer
section

open Polynomial

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {𝕂 L : Type*} [NontriviallyNormedField 𝕂] [IsUltrametricDist 𝕂] [CompleteSpace 𝕂]
  [Field L] [Algebra 𝕂 L] [Algebra.IsAlgebraic 𝕂 L]

variable (𝕂) in
abbrev NN (x : L) : ℝ := spectralNorm 𝕂 L x

theorem extensionSpectralNorm_mul (x y : L) : NN 𝕂 (x * y) = NN 𝕂 x * NN 𝕂 y := spectralAlgNorm_mul x y

theorem extensionSpectralNorm_add_le_max (x y : L) : NN 𝕂 (x + y) ≤ max (NN 𝕂 x) (NN 𝕂 y) :=
  isNonarchimedean_spectralNorm x y

theorem extensionSpectralNorm_neg (x : L) : NN 𝕂 (-x) = NN 𝕂 x :=
  spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic x)

theorem extensionSpectralNorm_sub_le_max (x y : L) : NN 𝕂 (x - y) ≤ max (NN 𝕂 x) (NN 𝕂 y) := by
  rw [sub_eq_add_neg]
  exact (extensionSpectralNorm_add_le_max x (-y)).trans (by rw [extensionSpectralNorm_neg])

theorem extensionSpectralNorm_algebraMap (f : 𝕂) : NN 𝕂 (algebraMap 𝕂 L f) = ‖f‖ := spectralNorm_extends f

theorem extensionSpectralNorm_one : NN 𝕂 (1 : L) = 1 := spectralNorm_one

theorem extensionSpectralNorm_nonneg (x : L) : 0 ≤ NN 𝕂 x := spectralNorm_nonneg x

variable (𝕂 L) in
def SpectralNormValuationRing₂ : ValuationSubring L where
  carrier := {x | NN 𝕂 x ≤ 1}
  mul_mem' {a b} ha hb := by
    show NN 𝕂 (a * b) ≤ 1
    rw [extensionSpectralNorm_mul]; exact mul_le_one₀ ha (extensionSpectralNorm_nonneg (𝕂 := 𝕂) b) hb
  one_mem' := extensionSpectralNorm_one.le
  add_mem' {a b} ha hb := (extensionSpectralNorm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by
    show NN 𝕂 (0 : L) ≤ 1
    rw [show NN 𝕂 (0 : L) = 0 from spectralNorm_zero]; exact zero_le_one
  neg_mem' {a} ha := by show NN 𝕂 (-a) ≤ 1; rw [extensionSpectralNorm_neg]; exact ha
  mem_or_inv_mem' x := by
    by_cases hx : x = 0
    · left; subst hx; show NN 𝕂 (0 : L) ≤ 1
      rw [show NN 𝕂 (0 : L) = 0 from spectralNorm_zero]; exact zero_le_one
    by_contra h
    push Not at h
    have h1 : 1 < NN 𝕂 x := not_le.1 h.1
    have h2 : 1 < NN 𝕂 x⁻¹ := not_le.1 h.2
    have h3 := extensionSpectralNorm_mul (𝕂 := 𝕂) x x⁻¹
    rw [mul_inv_cancel₀ hx, extensionSpectralNorm_one (𝕂 := 𝕂)] at h3
    nlinarith

theorem mem_spectralNormValuationRing {x : L} : x ∈ SpectralNormValuationRing₂ 𝕂 L ↔ NN 𝕂 x ≤ 1 := by rfl

variable (𝕂 L) in
def mI : AddSubgroup L where
  carrier := {x | NN 𝕂 x < 1}
  add_mem' {a b} ha hb := (extensionSpectralNorm_add_le_max a b).trans_lt (max_lt ha hb)
  zero_mem' := by
    show NN 𝕂 (0 : L) < 1
    rw [show NN 𝕂 (0 : L) = 0 from spectralNorm_zero]; exact zero_lt_one
  neg_mem' {a} ha := by show NN 𝕂 (-a) < 1; rw [extensionSpectralNorm_neg]; exact ha

theorem mem_maximalIdeal_iff_spectralNorm_lt_one {x : L} : x ∈ mI 𝕂 L ↔ NN 𝕂 x < 1 := by rfl

variable {k : Type*} [Field k] [IsAlgClosed k] [Algebra k 𝕂] [Algebra k L] [IsScalarTower k 𝕂 L]

theorem res_aux {x : L} (hx : NN 𝕂 x ≤ 1) (n : ℕ) (p : k[X]) (hp : p.Monic) (hn : p.natDegree ≤ n)
    (h : NN 𝕂 (aeval x p) < 1) : ∃ c : k, NN 𝕂 (x - algebraMap k L c) < 1 := by
  induction n generalizing p with
  | zero =>
    have : p = 1 := hp.natDegree_eq_zero.1 (by omega)
    rw [this, map_one, extensionSpectralNorm_one] at h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    by_cases h0 : p.natDegree = 0
    · exact ih p hp (by omega) h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast h0)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
    have hq : q.Monic := (monic_X_sub_C r).of_mul_monic_left hp
    have hdeg := natDegree_mul (monic_X_sub_C r).ne_zero hq.ne_zero
    rw [natDegree_X_sub_C] at hdeg
    rw [map_mul, extensionSpectralNorm_mul, map_sub, aeval_X, aeval_C] at h
    by_cases h1 : NN 𝕂 (x - algebraMap k L r) < 1
    · exact ⟨r, h1⟩
    · refine ih q hq (by omega) ?_
      have h1 : 1 ≤ NN 𝕂 (x - algebraMap k L r) := not_lt.1 h1
      nlinarith [extensionSpectralNorm_nonneg (𝕂 := 𝕂) (aeval x q)]

theorem resid (p2 : ∀ f : 𝕂, ‖f‖ ≤ 1 → ∃ c : k, ‖f - algebraMap k 𝕂 c‖ < 1) {x : L} (hx : NN 𝕂 x ≤ 1) :
    ∃ c : k, NN 𝕂 (x - algebraMap k L c) < 1 := by
  have hint : IsIntegral 𝕂 x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set P := minpoly 𝕂 x with hPd
  have hP : P.Monic := minpoly.monic hint
  have hco : ∀ i, ‖P.coeff i‖ ≤ 1 := (spectralValue_le_one_iff hP).1 hx
  choose c hc using fun i => p2 _ (hco i)
  set n := P.natDegree with hn
  set q : k[X] := ∑ i ∈ Finset.range n, Polynomial.C (c i) * X ^ i with hq
  have hqd : q.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hq, finset_sum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.1 hi; omega)]
  have hmon : (X ^ n + q).Monic := monic_X_pow_add hqd
  have hnd : (X ^ n + q).natDegree ≤ n := by
    exact natDegree_add_le_of_degree_le (natDegree_X_pow_le n) (natDegree_le_of_degree_le hqd.le)
  refine res_aux hx n _ hmon hnd ?_
  have e0 : aeval x P = 0 := minpoly.aeval 𝕂 x
  have e1 : x ^ n + ∑ i ∈ Finset.range n, algebraMap 𝕂 L (P.coeff i) * x ^ i = 0 := by
    conv at e0 => lhs; rw [hP.as_sum]
    simpa [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] using e0
  have e2 : aeval x (X ^ n + q) =
      ∑ i ∈ Finset.range n, algebraMap 𝕂 L (algebraMap k 𝕂 (c i) - P.coeff i) * x ^ i := by
    have : aeval x (X ^ n + q) = x ^ n + ∑ i ∈ Finset.range n, algebraMap k L (c i) * x ^ i := by
      simp [hq, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C]
    rw [this]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have hs : ∀ c : k, algebraMap 𝕂 L (algebraMap k 𝕂 c) = algebraMap k L c :=
      fun c => (IsScalarTower.algebraMap_apply k 𝕂 L c).symm
    simp only [hs]
    linear_combination e1
  rw [e2]
  refine (mem_maximalIdeal_iff_spectralNorm_lt_one (𝕂 := 𝕂)).1 (sum_mem fun i _ => (mem_maximalIdeal_iff_spectralNorm_lt_one (𝕂 := 𝕂)).2 ?_)
  rw [extensionSpectralNorm_mul, extensionSpectralNorm_algebraMap, norm_sub_rev]
  have h4 : x ^ i ∈ SpectralNormValuationRing₂ 𝕂 L := pow_mem ((mem_spectralNormValuationRing (𝕂 := 𝕂)).2 hx) i
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hc i) h4

end DworkFamily.M.SpectralNormValuationRing

namespace DworkFamily.M.SpectralNormValuationRing

section loc
variable {k 𝕂 Ω C : Type*} [Field k] [IsAlgClosed k] [NontriviallyNormedField 𝕂] [IsUltrametricDist 𝕂]
  [CompleteSpace 𝕂] [Algebra k 𝕂] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]
  [Algebra (RatFunc k) 𝕂] [IsScalarTower k (RatFunc k) 𝕂]
  [Field C] [Algebra 𝕂 C] [Algebra.IsAlgebraic 𝕂 C] [Algebra (RatFunc k) C]
  [IsScalarTower (RatFunc k) 𝕂 C] [Algebra Ω C] [IsScalarTower (RatFunc k) Ω C] [Algebra k C]
  [IsScalarTower k 𝕂 C]

theorem val_lt {j : Ω →+* C} {x : Ω} (hx : NN 𝕂 (j x) < 1) :
    ((SpectralNormValuationRing₂ 𝕂 C).comap j).valuation x < 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  have h1 : x⁻¹ ∉ (SpectralNormValuationRing₂ 𝕂 C).comap j := by
    intro h
    have h2 : NN 𝕂 (j x⁻¹) ≤ 1 := h
    have h3 := extensionSpectralNorm_mul (𝕂 := 𝕂) (j x) (j x⁻¹)
    rw [← map_mul, mul_inv_cancel₀ h0, map_one, extensionSpectralNorm_one (𝕂 := 𝕂)] at h3
    nlinarith [extensionSpectralNorm_nonneg (𝕂 := 𝕂) (j x), extensionSpectralNorm_nonneg (𝕂 := 𝕂) (j x⁻¹)]
  rw [← ValuationSubring.valuation_le_one_iff, not_le, map_inv₀] at h1
  have h2 : ((SpectralNormValuationRing₂ 𝕂 C).comap j).valuation x ≠ 0 := by simpa using h0
  exact (one_lt_inv₀ (zero_lt_iff.2 h2)).1 h1

theorem fixLoc (p1 : ∀ c : k, ‖algebraMap k 𝕂 c‖ ≤ 1)
    (p2 : ∀ f : 𝕂, ‖f‖ ≤ 1 → ∃ c : k, ‖f - algebraMap k 𝕂 c‖ < 1) (a : k) (t : 𝕂) (ht : ‖t‖ < 1)
    (hX : algebraMap (RatFunc k) 𝕂 RatFunc.X = algebraMap k 𝕂 a + t)
    (E : IntermediateField (RatFunc k) Ω)
    (hin : ∀ O : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ O) →
      algebraMap (RatFunc k) Ω RatFunc.X ∈ O →
      O.valuation (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a) < 1 →
      ∀ g : Ω ≃ₐ[RatFunc k] Ω, (∀ z, g z ∈ O ↔ z ∈ O) → (∀ z ∈ O, O.valuation (g z - z) < 1) →
      ∀ e ∈ E, g e = e)
    (σ : C ≃ₐ[𝕂] C) {e : Ω} (he : e ∈ E) : σ (algebraMap Ω C e) = algebraMap Ω C e := by
  set j := algebraMap Ω C with hj
  have hk : ∀ c : k, j (algebraMap k Ω c) = algebraMap 𝕂 C (algebraMap k 𝕂 c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) Ω, hj,
      ← IsScalarTower.algebraMap_apply (RatFunc k) Ω C,
      IsScalarTower.algebraMap_apply (RatFunc k) 𝕂 C,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) 𝕂]
  have hw : j (algebraMap (RatFunc k) Ω RatFunc.X) = algebraMap 𝕂 C (algebraMap k 𝕂 a + t) := by
    rw [hj, ← IsScalarTower.algebraMap_apply (RatFunc k) Ω C,
      IsScalarTower.algebraMap_apply (RatFunc k) 𝕂 C, hX]
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, inferInstance⟩
  let g : Ω ≃ₐ[RatFunc k] Ω := (σ.restrictScalars (RatFunc k)).restrictNormal Ω
  have hg : ∀ z, j (g z) = σ (j z) := fun z =>
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars (RatFunc k)) Ω z
  have hσ : ∀ x, NN 𝕂 (σ x) = NN 𝕂 x := fun x => (spectralNorm_eq_of_equiv σ x).symm
  have hO : ∀ z, z ∈ (SpectralNormValuationRing₂ 𝕂 C).comap j ↔ NN 𝕂 (j z) ≤ 1 := fun z => Iff.rfl
  have := hin ((SpectralNormValuationRing₂ 𝕂 C).comap j)
    (fun c => by rw [hO, hk, extensionSpectralNorm_algebraMap]; exact p1 c)
    (by
      rw [hO, hw, extensionSpectralNorm_algebraMap]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (p1 a) ht.le))
    (val_lt (by
      rw [map_sub, hw, hk, ← map_sub, add_sub_cancel_left, extensionSpectralNorm_algebraMap]; exact ht))
    g (fun z => by rw [hO, hO, hg, hσ])
    (fun z hz => val_lt (by
      obtain ⟨c, hc⟩ := resid (k := k) (L := C) p2 ((hO z).1 hz)
      have h1 : NN 𝕂 (σ (j z) - algebraMap k C c) < 1 := by
        have : σ (j z) - algebraMap k C c = σ (j z - algebraMap k C c) := by
          rw [map_sub, IsScalarTower.algebraMap_apply k 𝕂 C, AlgEquiv.commutes]
        rw [this, hσ]; exact hc
      have h2 : j (g z - z) = (σ (j z) - algebraMap k C c) - (j z - algebraMap k C c) := by
        rw [map_sub, hg]; ring
      rw [h2]
      exact (extensionSpectralNorm_sub_le_max _ _).trans_lt (max_lt h1 hc)))
    e he
  rw [← hg, this]

end loc

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open LaurentSeries HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

section leib
variable (R : Type*) [CommRing R]

theorem derivative_coeff' (x : LaurentSeries R) (n : ℤ) :
    (derivative R x).coeff n = (n + 1) • x.coeff (n + 1) := by
  simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right]

theorem derivative_single_one_mul' (n : ℤ) (x : LaurentSeries R) :
    derivative R (HahnSeries.single n (1 : R) * x) =
      HahnSeries.single (n - 1) (n : R) * x + HahnSeries.single n (1 : R) * derivative R x := by
  ext m
  simp only [HahnSeries.coeff_add, derivative_coeff', HahnSeries.coeff_single_mul, one_mul, zsmul_eq_mul]
  rw [show m - (n - 1) = m - n + 1 by ring, show m + 1 - n = m - n + 1 by ring]
  push_cast
  ring

theorem coeff_ofPowerSeries_of_neg' (p : PowerSeries R) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_range
  rintro ⟨k, hk⟩
  change (k : ℤ) = m at hk
  omega

theorem derivative_ofPowerSeries' (p : PowerSeries R) :
    derivative R (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ R (CompatibilityTheory.PowerSeries.derivative R p) := by
  ext m
  rw [derivative_coeff']
  rcases lt_trichotomy m (-1) with hm | rfl | hm
  · rw [coeff_ofPowerSeries_of_neg' R _ (by omega), coeff_ofPowerSeries_of_neg' R _ (by omega), smul_zero]
  · rw [neg_add_cancel, zero_smul, coeff_ofPowerSeries_of_neg' R _ (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
    have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_derivative, zsmul_eq_mul]
    push_cast
    ring

theorem derivative_mul' (x y : LaurentSeries R) :
    derivative R (x * y) = x * derivative R y + derivative R x * y := by
  obtain ⟨a, P, rfl⟩ :
      ∃ (a : ℤ) (P : PowerSeries R), x = HahnSeries.single a (1 : R) * HahnSeries.ofPowerSeries ℤ R P :=
    ⟨x.order, x.powerSeriesPart, (single_order_mul_powerSeriesPart x).symm⟩
  obtain ⟨b, Q, rfl⟩ :
      ∃ (b : ℤ) (Q : PowerSeries R), y = HahnSeries.single b (1 : R) * HahnSeries.ofPowerSeries ℤ R Q :=
    ⟨y.order, y.powerSeriesPart, (single_order_mul_powerSeriesPart y).symm⟩
  have hab : HahnSeries.single (a + b) (1 : R) = HahnSeries.single a 1 * HahnSeries.single b 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have h1 : HahnSeries.single (a + b - 1) (((a + b : ℤ)) : R) =
      HahnSeries.single (a - 1) (a : R) * HahnSeries.single b 1 +
        HahnSeries.single a 1 * HahnSeries.single (b - 1) (b : R) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, one_mul,
      show a - 1 + b = a + b - 1 by ring, show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add,
      Int.cast_add]
  have hPQ : HahnSeries.single a (1 : R) * HahnSeries.ofPowerSeries ℤ R P *
        (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ R Q) =
      HahnSeries.single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (P * Q) := by
    rw [map_mul, hab]; ring
  rw [hPQ, derivative_single_one_mul', derivative_ofPowerSeries', (CompatibilityTheory.PowerSeries.derivative R).leibniz, smul_eq_mul,
    smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_single_one_mul', derivative_single_one_mul',
    derivative_ofPowerSeries', derivative_ofPowerSeries', hab, h1]
  ring
end leib

variable {k : Type*} [Field k]

theorem aM (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem smul_L (c : k) (f : LaurentSeries k) : c • f = HahnSeries.single 0 c * f := by
  ext n; simp [HahnSeries.coeff_smul]

def dL : Derivation k (LaurentSeries k) (LaurentSeries k) where
  toFun f := derivative k f
  map_add' a b := map_add _ a b
  map_smul' c f := by
    rw [RingHom.id_apply]
    refine (congrArg (fun g => derivative k g) ((Algebra.smul_def c f).trans
      (congrArg (· * f) (aM c)))).trans ?_
    rw [smul_L]
    ext n
    simp only [derivative_coeff', coeff_single_zero_mul, zsmul_eq_mul]
    ring
  map_one_eq_zero' := by
    ext n
    show (derivative k (1 : LaurentSeries k)).coeff n = 0
    rw [derivative_coeff', HahnSeries.coeff_one]
    split_ifs with h
    · have : n = -1 := by omega
      subst this; simp
    · simp
  leibniz' a b := by
    show derivative k (a * b) = a • derivative k b + b • derivative k a
    rw [derivative_mul', smul_eq_mul, smul_eq_mul, mul_comm (derivative k a) b]

theorem coeff_dL (x : LaurentSeries k) (n : ℤ) : (dL x).coeff n = ((n : k) + 1) * x.coeff (n + 1) := by
  show (derivative k x).coeff n = _
  rw [derivative_coeff', zsmul_eq_mul]; push_cast; ring

def LaurentValuationRing (k : Type*) [Field k] : ValuationSubring (LaurentSeries k) where
  carrier := {f | 0 ≤ f.orderTop}
  mul_mem' {a b} ha hb := by
    show 0 ≤ (a * b).orderTop
    rw [orderTop_mul]; exact add_nonneg ha hb
  one_mem' := by show 0 ≤ (1 : LaurentSeries k).orderTop; simp
  add_mem' {a b} ha hb := show 0 ≤ (a + b).orderTop from le_trans (le_min ha hb) min_orderTop_le_orderTop_add
  zero_mem' := by show 0 ≤ (0 : LaurentSeries k).orderTop; simp
  neg_mem' {a} ha := by show 0 ≤ (-a).orderTop; rwa [orderTop_neg]
  mem_or_inv_mem' x := by
    by_cases hx : x = 0
    · left; subst hx; show 0 ≤ (0 : LaurentSeries k).orderTop; simp
    by_contra h
    push Not at h
    have h1 : x.orderTop < 0 := not_le.1 h.1
    have h2 : (x⁻¹).orderTop < 0 := not_le.1 h.2
    have h3 : (x * x⁻¹).orderTop = 0 := by rw [mul_inv_cancel₀ hx]; simp
    rw [orderTop_mul] at h3
    have h4 : 0 ≤ x.order ∨ x.order < 0 := le_or_gt _ _
    have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
    rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hxi] at h3
    rw [← order_eq_orderTop_of_ne_zero hx] at h1
    rw [← order_eq_orderTop_of_ne_zero hxi] at h2
    norm_cast at h1 h2 h3
    omega

theorem mem_laurentValuationRing {f : LaurentSeries k} : f ∈ LaurentValuationRing k ↔ 0 ≤ f.orderTop := by rfl

theorem mem_laurentValuationRing_iff_coeff {f : LaurentSeries k} : f ∈ LaurentValuationRing k ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  rw [mem_laurentValuationRing]
  constructor
  · intro h n hn
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)
  · intro h
    by_contra h2
    have h3 : f.orderTop < 0 := not_le.1 h2
    have hf : f ≠ 0 := by rintro rfl; simp at h3
    rw [zero_le_orderTop_iff] at h2
    exact hf (coeff_order_eq_zero.1 (h _ (not_le.1 h2)))

theorem dL_mem_OL_of_mem {f : LaurentSeries k} (h : f ∈ LaurentValuationRing k) : dL f ∈ LaurentValuationRing k := by
  rw [mem_laurentValuationRing_iff_coeff] at h ⊢
  intro n hn
  rw [coeff_dL]
  rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h0 | h0
  · have : n = -1 := by omega
    subst this; simp
  · rw [h _ h0, mul_zero]

variable [CharZero k]

theorem orderTop_dL {f : LaurentSeries k} (hf : f ≠ 0) (h0 : f.order ≠ 0) :
    (dL f).orderTop = ((f.order - 1 : ℤ) : WithTop ℤ) := by
  have hc : (dL f).coeff (f.order - 1) ≠ 0 := by
    rw [coeff_dL, sub_add_cancel]
    refine mul_ne_zero ?_ ?_
    · have : ((f.order : ℤ) : k) ≠ 0 := by exact_mod_cast h0
      push_cast; simpa using this
    · exact fun h => hf (coeff_order_eq_zero.1 h)
  refine orderTop_eq_of_le (by simpa using hc) ?_
  intro g hg
  by_contra hlt
  have hlt : g < f.order - 1 := not_le.1 hlt
  have : (dL f).coeff g = 0 := by
    rw [coeff_dL, coeff_eq_zero_of_lt_order (by omega), mul_zero]
  exact (HahnSeries.mem_support _ _).1 hg this

theorem eq_const_of_dL_eq_zero {f : LaurentSeries k} (h : dL f = 0) : f = algebraMap k _ (f.coeff 0) := by
  ext n
  by_cases hn : n = 0
  · subst hn; rw [aM]; simp
  · have := congrArg (fun g => HahnSeries.coeff g (n - 1)) h
    simp only [coeff_dL, sub_add_cancel, coeff_zero] at this
    have h2 : ((n - 1 : ℤ) : k) + 1 ≠ 0 := by
      have : ((n : ℤ) : k) ≠ 0 := by exact_mod_cast hn
      push_cast; simpa using this
    have h3 := (mul_eq_zero.1 this).resolve_left h2
    rw [h3, aM, coeff_single_of_ne hn]

theorem op_mem {A f : LaurentSeries k} (hA : A.orderTop = 1) (h : f ∈ LaurentValuationRing k) :
    1 ≤ (A * dL f).orderTop := by
  rw [orderTop_mul, hA]
  have := dL_mem_OL_of_mem h
  rw [mem_laurentValuationRing] at this
  calc (1 : WithTop ℤ) = 1 + 0 := by simp
    _ ≤ _ := by gcongr

theorem op_eq {A f : LaurentSeries k} (hA : A.orderTop = 1) (hf : f ≠ 0) (h0 : f.order ≠ 0) :
    (A * dL f).orderTop = f.orderTop := by
  rw [orderTop_mul, hA, orderTop_dL hf h0, ← order_eq_orderTop_of_ne_zero hf]
  norm_cast
  ring

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]

section basic
variable (D : Derivation k E E) (ι : E →ₐ[k] LaurentSeries k) (A : LaurentSeries k)

def IsEig (y : E) : Prop := y ≠ 0 ∧ ∃ c : k, D y = algebraMap k E c * y

variable {D ι A}

theorem wt_false (h : (1 : WithTop ℤ) ≤ 0) : False := by
  have : (1 : ℤ) ≤ 0 := by exact_mod_cast h
  omega

theorem ι_inj {x y : E} (h : ι x = ι y) : x = y := ι.toRingHom.injective h

theorem ι_ne {x : E} (h : x ≠ 0) : ι x ≠ 0 := fun h0 => h (ι_inj (ι := ι) (by rw [h0, map_zero]))

theorem A_ne (hA : A.orderTop = 1) : A ≠ 0 := by
  rintro rfl
  simp at hA

theorem exists_eq_algebraMap_of_derivation_eq_zero (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) {z : E} (h : D z = 0) :
    ∃ c : k, z = algebraMap k E c := by
  have h1 := hι z
  rw [h, map_zero] at h1
  have h2 : dL (ι z) = 0 := (mul_eq_zero.1 h1.symm).resolve_left (A_ne hA)
  refine ⟨(ι z).coeff 0, ι_inj (ι := ι) ?_⟩
  rw [AlgHom.commutes]
  exact eq_const_of_dL_eq_zero h2

theorem no_one (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) (h : E) : D h ≠ 1 := by
  intro h1
  have h2 := hι h
  rw [h1, map_one] at h2
  by_cases hm : ι h ∈ LaurentValuationRing k
  · have := op_mem hA hm
    rw [← h2, orderTop_one] at this
    exact wt_false this
  · have hf : ι h ≠ 0 := by
      intro h0; exact hm (by rw [h0]; exact zero_mem _)
    have ho : (ι h).order ≠ 0 := by
      intro h0
      apply hm
      rw [mem_laurentValuationRing, zero_le_orderTop_iff, h0]
    have := op_eq hA hf ho
    rw [← h2] at this
    apply hm
    rw [mem_laurentValuationRing, ← this, orderTop_one]

theorem order_aM {c : k} (hc : c ≠ 0) : (algebraMap k (LaurentSeries k) c).order = 0 := by
  rw [aM, order_single hc]

theorem eig_zero (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) {y : E} {c : k}
    (hy : y ≠ 0) (hc : D y = algebraMap k E c * y) (ho : (ι y).order = 0) : c = 0 := by
  by_contra hc0
  have hf := ι_ne (ι := ι) hy
  have h1 : ι (D y) = algebraMap k _ c * ι y := by rw [hc, map_mul, AlgHom.commutes]
  have hm : ι y ∈ LaurentValuationRing k := by rw [mem_laurentValuationRing, zero_le_orderTop_iff, ho]
  have h2 := op_mem hA hm
  have hc1 : algebraMap k (LaurentSeries k) c ≠ 0 := by
    rw [aM]; simpa using hc0
  rw [← hι, h1, orderTop_mul, ← order_eq_orderTop_of_ne_zero hf, ho,
    ← order_eq_orderTop_of_ne_zero hc1, order_aM hc0] at h2
  exact wt_false (by simpa using h2)

theorem IsEig.mul {x y : E} (hx : IsEig D x) (hy : IsEig D y) : IsEig D (x * y) := by
  obtain ⟨hx0, a, ha⟩ := hx
  obtain ⟨hy0, b, hb⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, a + b, ?_⟩
  rw [Derivation.leibniz, ha, hb, map_add, smul_eq_mul, smul_eq_mul]
  ring

theorem IsEig.inv {x : E} (hx : IsEig D x) : IsEig D x⁻¹ := by
  obtain ⟨hx0, a, ha⟩ := hx
  refine ⟨inv_ne_zero hx0, -a, ?_⟩
  have h := D.leibniz x x⁻¹
  rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, ha, smul_eq_mul, smul_eq_mul] at h
  rw [map_neg]
  field_simp
  field_simp at h
  linear_combination -h

theorem isEig_one : IsEig D (1 : E) := ⟨one_ne_zero, 0, by simp⟩

theorem isEig_const {c : k} (hc : c ≠ 0) : IsEig D (algebraMap k E c) :=
  ⟨by simpa using hc, 0, by simp⟩

theorem IsEig.pow {x : E} (hx : IsEig D x) (n : ℕ) : IsEig D (x ^ n) := by
  induction n with
  | zero => simpa using isEig_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem IsEig.zpow {x : E} (hx : IsEig D x) (n : ℤ) : IsEig D (x ^ n) := by
  cases n with
  | ofNat n => simpa using hx.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hx.pow _).inv

theorem order_ι_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (ι (x * y)).order = (ι x).order + (ι y).order := by
  rw [map_mul]
  exact order_mul (ι_ne hx) (ι_ne hy)

theorem order_ι_inv {x : E} (hx : x ≠ 0) : (ι x⁻¹).order = -(ι x).order := by
  have := order_ι_mul (ι := ι) hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, map_one, order_one] at this
  omega

theorem order_ι_pow {x : E} (hx : x ≠ 0) (n : ℕ) : (ι (x ^ n)).order = n * (ι x).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, order_ι_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem order_ι_zpow {x : E} (hx : x ≠ 0) (n : ℤ) : (ι (x ^ n)).order = n * (ι x).order := by
  cases n with
  | ofNat n => simpa using order_ι_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, order_ι_inv (pow_ne_zero _ hx), order_ι_pow hx]
    simp [Int.negSucc_eq]; ring

theorem order_ι_const {c : k} (hc : c ≠ 0) : (ι (algebraMap k E c)).order = 0 := by
  rw [AlgHom.commutes, order_aM hc]

variable (D ι) in
def Sg : AddSubgroup ℤ where
  carrier := {m | ∃ y, IsEig D y ∧ (ι y).order = m}
  zero_mem' := ⟨1, isEig_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, hx.mul hy, order_ι_mul hx.1 hy.1⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, hx.inv, order_ι_inv hx.1⟩

theorem eig_const (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) {y : E}
    (hy : IsEig D y) (ho : (ι y).order = 0) : ∃ c : k, c ≠ 0 ∧ y = algebraMap k E c := by
  obtain ⟨hy0, c, hc⟩ := hy
  have := eig_zero hA hι hy0 hc ho
  subst this
  rw [map_zero, zero_mul] at hc
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_derivation_eq_zero hA hι hc
  exact ⟨c, by rintro rfl; simp at hy0, rfl⟩

theorem eig_struct [IsAlgClosed k] (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) {w : E}
    (hw : D w = w) (hw0 : w ≠ 0) (he : 0 < (ι w).order) :
    ∃ (M : ℕ) (y : E), 0 < M ∧ y ^ M = w ∧
      ∀ y', IsEig D y' → ∃ (c : k) (q : ℤ), y' = algebraMap k E c * y ^ q := by
  have hwE : IsEig D w := ⟨hw0, 1, by simp [hw]⟩
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (Sg D ι)
  have hmem : ∀ m, (∃ y, IsEig D y ∧ (ι y).order = m) ↔ m ∈ AddSubgroup.closure {a} := by
    intro m; rw [← ha]; rfl
  obtain ⟨y0, hy0, hy0o⟩ : ∃ y, IsEig D y ∧ (ι y).order = |a| := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem a).2 (AddSubgroup.subset_closure rfl)
    · exact (hmem (-a)).2 (neg_mem (AddSubgroup.subset_closure rfl))
  have hdiv : ∀ y, IsEig D y → ∃ q : ℤ, (ι y).order = q * |a| := by
    intro y hy
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.1 ((hmem _).1 ⟨y, hy, rfl⟩)
    rcases abs_choice a with h | h
    · exact ⟨n, by rw [h, ← hn]; simp⟩
    · exact ⟨-n, by rw [h, ← hn]; simp⟩
  obtain ⟨q, hq⟩ := hdiv w hwE
  have hd : 0 < |a| := by
    rcases (abs_nonneg a).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; omega
  have hq0 : 0 < q := by
    rw [hq] at he
    exact (pos_iff_pos_of_mul_pos he).2 hd
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, q = M := ⟨q.toNat, by omega⟩
  have hM : 0 < M := by exact_mod_cast hq0
  have hr : IsEig D (y0 ^ M * w⁻¹) := (hy0.pow M).mul hwE.inv
  have hro : (ι (y0 ^ M * w⁻¹)).order = 0 := by
    rw [order_ι_mul (pow_ne_zero _ hy0.1) (inv_ne_zero hw0), order_ι_pow hy0.1, order_ι_inv hw0, hy0o, hq]
    ring
  obtain ⟨c, hc0, hc⟩ := eig_const hA hι hr hro
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hM
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hc'
    exact hc0 hc'.symm
  have hcE : algebraMap k E c' ≠ 0 := by simpa using hc'0
  set y := y0 * (algebraMap k E c')⁻¹ with hy
  have hyE : IsEig D y := hy0.mul (isEig_const hc'0).inv
  have hyo : (ι y).order = |a| := by
    rw [hy, order_ι_mul hy0.1 (inv_ne_zero hcE), order_ι_inv hcE, order_ι_const hc'0, hy0o]; simp
  have hpow : y ^ M = w := by
    rw [hy, mul_pow, inv_pow, ← map_pow, hc']
    have : y0 ^ M = algebraMap k E c * w := by
      rw [← hc]; field_simp [hw0]
    rw [this]
    have : algebraMap k E c ≠ 0 := by simpa using hc0
    field_simp
  refine ⟨M, y, hM, hpow, fun y' hy' => ?_⟩
  obtain ⟨r, hr'⟩ := hdiv y' hy'
  have hz : IsEig D (y' * (y ^ r)⁻¹) := hy'.mul (hyE.zpow r).inv
  have hzo : (ι (y' * (y ^ r)⁻¹)).order = 0 := by
    rw [order_ι_mul hy'.1 (inv_ne_zero (zpow_ne_zero _ hyE.1)), order_ι_inv (zpow_ne_zero _ hyE.1),
      order_ι_zpow hyE.1, hyo, hr']
    ring
  obtain ⟨c2, _, h2⟩ := eig_const hA hι hz hzo
  refine ⟨c2, r, ?_⟩
  rw [← h2]
  have := zpow_ne_zero r hyE.1
  field_simp

theorem semis [IsAlgClosed k] (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z))
    (L : Submodule k E) [FiniteDimensional k L] (hL : ∀ z ∈ L, D z ∈ L) :
    ∀ z ∈ L, z ∈ Submodule.span k {y | IsEig D y} := by
  let f : Module.End k L := D.toLinearMap.restrict hL
  have hf : ∀ x : L, ((f x : L) : E) = D (x : E) := fun x => rfl
  have key : ∀ (μ : k) (n : ℕ) (x : L), ((f - μ • (1 : Module.End k L)) ^ n) x = 0 → f x = μ • x := by
    intro μ n
    induction n with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by simpa using hx
      subst hx0; simp
    | succ n ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      have h1 := ih _ hx
      set z' : L := (f - μ • (1 : Module.End k L)) x with hz'
      have hz'e : f x = z' + μ • x := by
        rw [hz']; simp
      by_cases h0 : z' = 0
      · rw [hz'e, h0, zero_add]
      exfalso
      have hZ' : (z' : E) ≠ 0 := by simpa using h0
      have e1 : D (x : E) = (z' : E) + algebraMap k E μ * x := by
        rw [← hf, hz'e]; simp [Algebra.smul_def]
      have e2 : D (z' : E) = algebraMap k E μ * z' := by
        rw [← hf, h1]; simp [Algebra.smul_def]
      apply no_one hA hι ((x : E) / z')
      have e3 := D.leibniz ((x : E) / z') (z' : E)
      rw [div_mul_cancel₀ _ hZ', e1, e2, smul_eq_mul, smul_eq_mul] at e3
      have e4 : (z' : E) * D ((x : E) / z') = (z' : E) := by
        have : (x : E) / z' * (algebraMap k E μ * z') = algebraMap k E μ * x := by field_simp
        rw [this] at e3
        linear_combination -e3
      exact mul_left_cancel₀ hZ' (by rw [e4, mul_one])
  let P : Submodule k L := (Submodule.span k {y | IsEig D y}).comap L.subtype
  have h1 : (⨆ μ, f.maxGenEigenspace μ) ≤ P := by
    refine iSup_le fun μ x hx => ?_
    obtain ⟨n, hn⟩ := Module.End.mem_maxGenEigenspace f μ x |>.1 hx
    have h2 := key μ n x hn
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    show (x : E) ∈ Submodule.span k {y | IsEig D y}
    refine Submodule.subset_span ⟨by simpa using h0, μ, ?_⟩
    rw [← hf, h2]; simp [Algebra.smul_def]
  rw [Module.End.iSup_maxGenEigenspace_eq_top f] at h1
  intro z hz
  exact h1 (Submodule.mem_top (x := (⟨z, hz⟩ : L)))

theorem coreC [IsAlgClosed k] (hA : A.orderTop = 1) (hι : ∀ z, ι (D z) = A * dL (ι z)) {w : E}
    (hw : D w = w) (hw0 : w ≠ 0) (he : 0 < (ι w).order) (L : ℕ → Submodule k E)
    (fd : ∀ c, FiniteDimensional k (L c)) (st : ∀ c, ∀ z ∈ L c, D z ∈ L c) :
    ∃ (M : ℕ) (y : E), 0 < M ∧ y ^ M = w ∧
      ∀ T : IntermediateField k E, y ∈ T → ∀ c, ∀ z ∈ L c, z ∈ T := by
  obtain ⟨M, y, hM, hy, h⟩ := eig_struct hA hι hw hw0 he
  refine ⟨M, y, hM, hy, fun T hyT c z hz => ?_⟩
  have := fd c
  have h2 := semis hA hι (L c) (st c) z hz
  clear hz
  induction h2 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, q, rfl⟩ := h x hx
    exact mul_mem (T.algebraMap_mem c) (zpow_mem hyT q)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact T.smul_mem ha

end basic

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial TensorProduct HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable (k E : Type*) [Field k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E]

def wE : E := algebraMap (RatFunc k) E RatFunc.X

variable {k E}

section tower
variable [Algebra k[X] E] [IsScalarTower k[X] (RatFunc k) E] [IsScalarTower k k[X] E]
  [Algebra.IsSeparable (RatFunc k) E]

theorem fe : Algebra.FormallyEtale k[X] E := by
  have := Algebra.FormallyEtale.of_isLocalization (R := k[X]) (Rₘ := RatFunc k)
    (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale (RatFunc k) E := Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp k[X] (RatFunc k) E

theorem aX : algebraMap k[X] E X = wE k E := by
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) E, RatFunc.algebraMap_X, wE]

theorem exists_derivation_variable_eq_self : ∃ D : Derivation k E E, D (wE k E) = wE k E := by
  have := fe (k := k) (E := E)
  let δ : Derivation k k[X] E := mkDerivation k (wE k E)
  let ψ : E ⊗[k[X]] Ω[k[X]⁄k] →ₗ[E] E := LinearMap.liftBaseChange E δ.liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] E
  refine ⟨(ψ ∘ₗ e.symm.toLinearMap).compDer (KaehlerDifferential.D k E), ?_⟩
  show ψ (e.symm (KaehlerDifferential.D k E (wE k E))) = _
  rw [← aX (k := k), KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [ψ, δ, LinearMap.liftBaseChange_tmul]
  exact aX.symm

theorem derivation_eq_zero_of_variable_aux {M : Type*} [AddCommGroup M] [Module E M] [Module k M] [IsScalarTower k E M]
    (d : Derivation k E M) (h : d (wE k E) = 0) (z : E) : d z = 0 := by
  have := fe (k := k) (E := E)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] E
  have hp : ∀ p : k[X], d (algebraMap k[X] E p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n c =>
      have hc : algebraMap k[X] E (C c) = algebraMap k E c := by
        rw [IsScalarTower.algebraMap_apply k k[X] E, Polynomial.algebraMap_eq]
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aX, hc, Derivation.leibniz,
        Derivation.map_algebraMap, Derivation.leibniz_pow, h]
      simp
  have hk : ∀ t : E ⊗[k[X]] Ω[k[X]⁄k], d.liftKaehlerDifferential (e t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul t ω =>
      have h2 : d.liftKaehlerDifferential (KaehlerDifferential.map k k k[X] E ω) = 0 := by
        have hω : ω ∈ Submodule.span k[X] (Set.range (KaehlerDifferential.D k k[X])) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        clear t
        induction hω using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨p, rfl⟩ := hx
          rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hp]
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
        | smul q a _ ha =>
          rw [map_smul, ← algebraMap_smul E q, map_smul, ha, smul_zero]
      show d.liftKaehlerDifferential (KaehlerDifferential.mapBaseChange k k[X] E (t ⊗ₜ ω)) = 0
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, h2, smul_zero]
  have := hk (e.symm (KaehlerDifferential.D k E z))
  rw [LinearEquiv.apply_symm_apply, Derivation.liftKaehlerDifferential_comp_D] at this
  exact this

end tower

variable [Algebra.IsSeparable (RatFunc k) E]

section inst
variable (k E)
@[reducible] def polynomialAlgebraViaRatFunc : Algebra k[X] E :=
  ((algebraMap (RatFunc k) E).comp (algebraMap k[X] (RatFunc k))).toAlgebra
end inst

theorem exD : ∃ D : Derivation k E E, D (wE k E) = wE k E := by
  letI := polynomialAlgebraViaRatFunc k E
  haveI : IsScalarTower k[X] (RatFunc k) E := .of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] E := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k (RatFunc k) E, IsScalarTower.algebraMap_eq k k[X] (RatFunc k)]
    rfl)
  exact exists_derivation_variable_eq_self

theorem derivation_eq_zero_of_variable {M : Type*} [AddCommGroup M] [Module E M] [Module k M] [IsScalarTower k E M]
    (d : Derivation k E M) (h : d (wE k E) = 0) (z : E) : d z = 0 := by
  letI := polynomialAlgebraViaRatFunc k E
  haveI : IsScalarTower k[X] (RatFunc k) E := .of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] E := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k (RatFunc k) E, IsScalarTower.algebraMap_eq k k[X] (RatFunc k)]
    rfl)
  exact derivation_eq_zero_of_variable_aux d h z

theorem derivation_along_eq_zero_of_variable (ι : E →ₐ[k] LaurentSeries k) (f : E → LaurentSeries k) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hc : ∀ c : k, f (algebraMap k E c) = 0) (hl : ∀ a b, f (a * b) = ι a * f b + ι b * f a)
    (hw : f (wE k E) = 0) (z : E) : f z = 0 := by
  letI : Module E (LaurentSeries k) := Module.compHom _ ι.toRingHom
  have hsm : ∀ (a : E) (m : LaurentSeries k), a • m = ι a * m := fun _ _ => rfl
  haveI : IsScalarTower k E (LaurentSeries k) := ⟨fun c a m => by
    rw [hsm, Algebra.smul_def, map_mul, AlgHom.commutes, smul_L, hsm, aM, mul_assoc]⟩
  let d : Derivation k E (LaurentSeries k) :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun c a => by
        rw [RingHom.id_apply, Algebra.smul_def, hl, hc, mul_zero, add_zero, AlgHom.commutes, aM, smul_L]
      map_one_eq_zero' := by
        have := hc 1
        rwa [map_one] at this
      leibniz' := fun a b => by
        show f (a * b) = a • f b + b • f a
        rw [hl, hsm, hsm] }
  exact derivation_eq_zero_of_variable d hw z

variable [CharZero k]

theorem form {D : Derivation k E E} (hD : D (wE k E) = wE k E) (ι : E →ₐ[k] LaurentSeries k)
    (h' : dL (ι (wE k E)) ≠ 0) (z : E) :
    ι (D z) = ι (wE k E) / dL (ι (wE k E)) * dL (ι z) := by
  set W := ι (wE k E) with hW
  have h0 := derivation_along_eq_zero_of_variable ι (fun z => dL W * ι (D z) - W * dL (ι z))
    (fun a b => by simp only [map_add]; ring)
    (fun c => by simp [AlgHom.commutes])
    (fun a b => by
      simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
      ring)
    (by simp only [hD, ← hW]; ring) z
  field_simp
  linear_combination h0

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {k : Type*} [Field k]

theorem aM_mem (c : k) : algebraMap k (LaurentSeries k) c ∈ LaurentValuationRing k := by
  rw [aM, mem_laurentValuationRing_iff_coeff]
  intro n hn
  rw [coeff_single_of_ne hn.ne]

theorem aM_coeff0 (c : k) : (algebraMap k (LaurentSeries k) c).coeff 0 = c := by
  rw [aM]; simp

theorem coeff_eq_zero_of_mem_OL_of_nonpos {f : LaurentSeries k} (hf : f ∈ LaurentValuationRing k) (h0 : f.coeff 0 = 0) (n : ℤ) (hn : n ≤ 0) :
    f.coeff n = 0 := by
  rcases hn.lt_or_eq with h | rfl
  · exact mem_laurentValuationRing_iff_coeff.1 hf n h
  · exact h0

theorem coeff0_zero_mul {f g : LaurentSeries k} (hf : f ∈ LaurentValuationRing k) (h0 : f.coeff 0 = 0) (hg : g ∈ LaurentValuationRing k) :
    (f * g).coeff 0 = 0 := by
  have h1 : (1 : WithTop ℤ) ≤ f.orderTop := by
    rw [le_orderTop_iff_forall]
    intro n hn
    have : n < 1 := by exact_mod_cast hn
    exact coeff_eq_zero_of_mem_OL_of_nonpos hf h0 n (by omega)
  have h2 : (0 : WithTop ℤ) < (f * g).orderTop := by
    rw [orderTop_mul]
    have := mem_laurentValuationRing.1 hg
    calc (0 : WithTop ℤ) < 1 + 0 := by simp
      _ ≤ _ := by gcongr
  exact coeff_eq_zero_of_lt_orderTop h2

theorem coeff0_mul {f g : LaurentSeries k} (hf : f ∈ LaurentValuationRing k) (hg : g ∈ LaurentValuationRing k) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have h1 : f - algebraMap k _ (f.coeff 0) ∈ LaurentValuationRing k := sub_mem hf (aM_mem _)
  have h2 : (f - algebraMap k _ (f.coeff 0)).coeff 0 = 0 := by
    rw [HahnSeries.coeff_sub, aM_coeff0, sub_self]
  have h3 := coeff0_zero_mul h1 h2 hg
  rw [sub_mul, HahnSeries.coeff_sub, aM, coeff_single_zero_mul, sub_eq_zero] at h3
  exact h3

theorem aeval_mem {W : LaurentSeries k} (hW : W ∈ LaurentValuationRing k) (p : k[X]) : aeval W p ∈ LaurentValuationRing k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem (aM_mem c) (pow_mem hW n)

theorem aeval_coeff0 {W : LaurentSeries k} (hW : W ∈ LaurentValuationRing k) (p : k[X]) :
    (aeval W p).coeff 0 = p.eval (W.coeff 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, eval_add]
  | monomial n c =>
    rw [aeval_monomial, coeff0_mul (aM_mem c) (pow_mem hW n), aM_coeff0, eval_monomial]
    congr 1
    clear c
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, coeff0_mul (pow_mem hW n) hW, ih, pow_succ]

theorem order_of_coeff0 {f : LaurentSeries k} (hf : f ∈ LaurentValuationRing k) (h0 : f.coeff 0 ≠ 0) : f.order = 0 := by
  have h1 := order_le_of_coeff_ne_zero h0
  have h2 := zero_le_orderTop_iff.1 (mem_laurentValuationRing.1 hf)
  omega

theorem mem_of_order {f : LaurentSeries k} (h : 0 ≤ f.order) : f ∈ LaurentValuationRing k :=
  mem_laurentValuationRing.2 (zero_le_orderTop_iff.2 h)

theorem mem_of_pos {f : LaurentSeries k} (h : 0 < f.order) : f ∈ LaurentValuationRing k := mem_of_order h.le

theorem coeff0_of_pos {f : LaurentSeries k} (h : 0 < f.order) : f.coeff 0 = 0 :=
  coeff_eq_zero_of_lt_order h

theorem order_inv' {f : LaurentSeries k} (hf : f ≠ 0) : (f⁻¹).order = -f.order := by
  have := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at this
  omega

theorem order_aeval_neg {W : LaurentSeries k} (hW : W.order < 0) {p : k[X]} (hp : p ≠ 0) :
    (aeval W p).order = p.natDegree * W.order := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hU : 0 < (W⁻¹).order := by rw [order_inv' hW0]; omega
  letI : Invertible W := invertibleOfNonzero hW0
  have h := eval₂_reverse_mul_pow (algebraMap k (LaurentSeries k)) W p
  rw [invOf_eq_inv] at h
  have h1 : eval₂ (algebraMap k (LaurentSeries k)) W⁻¹ p.reverse = aeval W⁻¹ p.reverse := rfl
  have h2 : eval₂ (algebraMap k (LaurentSeries k)) W p = aeval W p := rfl
  rw [h1, h2] at h
  have hc : (aeval W⁻¹ p.reverse).coeff 0 ≠ 0 := by
    rw [aeval_coeff0 (mem_of_pos hU), coeff0_of_pos hU, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    simpa using hp
  have ho := order_of_coeff0 (aeval_mem (mem_of_pos hU) _) hc
  have hne : aeval W⁻¹ p.reverse ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  rw [← h, order_mul hne (pow_ne_zero _ hW0), ho, zero_add]
  clear h h1 h2 hc ho hne
  induction p.natDegree with
  | zero => simp
  | succ n ih => rw [pow_succ, order_mul (pow_ne_zero _ hW0) hW0, ih]; push_cast; ring

theorem order_aeval_pos {W : LaurentSeries k} (hW : 0 < W.order) {p : k[X]} (hp : p.eval 0 ≠ 0) :
    (aeval W p).order = 0 := by
  refine order_of_coeff0 (aeval_mem (mem_of_pos hW) _) ?_
  rwa [aeval_coeff0 (mem_of_pos hW), coeff0_of_pos hW]

theorem mem_laurentValuationRing_of_root_monic {Q : (LaurentSeries k)[X]} (hQ : Q.Monic) (hc : ∀ i, Q.coeff i ∈ LaurentValuationRing k)
    {x : LaurentSeries k} (hx : Q.eval x = 0) : x ∈ LaurentValuationRing k := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (LaurentValuationRing k) (LaurentSeries k)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have hi : IsIntegral (LaurentValuationRing k) x := ⟨q, hm, by rw [← Polynomial.eval_map, hq, hx]⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact y.2

theorem aeval_mul_pow_mem {W U : LaurentSeries k} (hU : U ∈ LaurentValuationRing k) (hWU : W * U = 1) (p : k[X]) (c : ℕ)
    (hp : p.natDegree ≤ c) : aeval W p * U ^ c ∈ LaurentValuationRing k := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hi' : i ≤ c := by
    have := Finset.mem_range.1 hi; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [Algebra.smul_def]
  have : algebraMap k _ (p.coeff i) * W ^ i * U ^ (i + j) = algebraMap k _ (p.coeff i) * U ^ j := by
    rw [_root_.pow_add, mul_assoc, ← mul_assoc (W ^ i), ← mul_pow, hWU, one_pow, one_mul]
  rw [this]
  exact mul_mem (aM_mem _) (pow_mem hU j)

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]

def tA (a : k) : LaurentSeries k := algebraMap k _ a + HahnSeries.single 1 1

def IntegralAtExpansions (C : Set (E →ₐ[k] LaurentSeries k)) (t : E) : Submodule k E where
  carrier := {z | ∀ ι ∈ C, ι (t * z) ∈ LaurentValuationRing k}
  zero_mem' := fun ι _ => by rw [mul_zero, map_zero]; exact zero_mem _
  add_mem' := fun {a b} ha hb ι hι => by
    rw [mul_add, map_add]; exact add_mem (ha ι hι) (hb ι hι)
  smul_mem' := fun c a ha ι hι => by
    rw [Algebra.smul_def, mul_left_comm, map_mul, AlgHom.commutes]
    exact mul_mem (aM_mem c) (ha ι hι)

theorem mem_integralAtExpansions {C : Set (E →ₐ[k] LaurentSeries k)} {t z : E} : z ∈ IntegralAtExpansions C t ↔ ∀ ι ∈ C, ι (t * z) ∈ LaurentValuationRing k :=
  Iff.rfl

theorem mul_mem_integralAtExpansions {C : Set (E →ₐ[k] LaurentSeries k)} {t t' z z' : E} (h : z ∈ IntegralAtExpansions C t) (h' : z' ∈ IntegralAtExpansions C t') :
    z * z' ∈ IntegralAtExpansions C (t * t') := fun ι hι => by
  rw [mul_mul_mul_comm, map_mul]; exact mul_mem (h ι hι) (h' ι hι)

theorem mem_Rg_mul_of_mem {C : Set (E →ₐ[k] LaurentSeries k)} {t t' z : E} (h : z ∈ IntegralAtExpansions C t)
    (h' : ∀ ι ∈ C, ι t' ∈ LaurentValuationRing k) : z ∈ IntegralAtExpansions C (t * t') := fun ι hι => by
  rw [mul_right_comm, map_mul]; exact mul_mem (h ι hι) (h' ι hι)

theorem map_mem_Rg_of_fixed {C : Set (E →ₐ[k] LaurentSeries k)} {t z : E} (g : E →ₐ[k] E) (hg : g t = t)
    (hC : ∀ ι ∈ C, ι.comp g ∈ C) (h : z ∈ IntegralAtExpansions C t) : g z ∈ IntegralAtExpansions C t := fun ι hι => by
  have := h _ (hC ι hι)
  rwa [AlgHom.comp_apply, map_mul, hg] at this

theorem derivation_mem_Rg {C : Set (E →ₐ[k] LaurentSeries k)} {t z : E} {D : Derivation k E E} (ht : IsEig D t)
    (hC : ∀ ι ∈ C, ∀ x, ι x ∈ LaurentValuationRing k → ι (D x) ∈ LaurentValuationRing k) (h : z ∈ IntegralAtExpansions C t) : D z ∈ IntegralAtExpansions C t := fun ι hι => by
  obtain ⟨-, μ, hμ⟩ := ht
  have h1 := hC ι hι _ (h ι hι)
  have h2 : t * D z = D (t * z) - algebraMap k E μ * (t * z) := by
    rw [Derivation.leibniz, hμ, smul_eq_mul, smul_eq_mul]; ring
  have h3 : ι (algebraMap k E μ * (t * z)) = algebraMap k _ μ * ι (t * z) := by
    rw [map_mul, AlgHom.commutes]
  rw [h2, map_sub, h3]
  exact sub_mem h1 (mul_mem (aM_mem μ) (h ι hι))

variable [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]

variable (k E)
def ExpansionsAtNonzeroPoints : Set (E →ₐ[k] LaurentSeries k) := {ι | ∃ a : k, a ≠ 0 ∧ ι (wE k E) = tA a}
def S0 : Set (E →ₐ[k] LaurentSeries k) := {ι | 0 < (ι (wE k E)).order}
def ExpansionsAtInfinity : Set (E →ₐ[k] LaurentSeries k) := {ι | (ι (wE k E)).order < 0}
def Lc (c : ℕ) : Submodule k E :=
  IntegralAtExpansions (ExpansionsAtNonzeroPoints k E) 1 ⊓ IntegralAtExpansions (S0 k E) (wE k E ^ c) ⊓ IntegralAtExpansions (ExpansionsAtInfinity k E) ((wE k E)⁻¹ ^ c)
variable {k E}

theorem wE_ne_zero : wE k E ≠ 0 := by
  rw [wE, Ne, map_eq_zero]; exact RatFunc.X_ne_zero

theorem mem_Lc {c : ℕ} {z : E} : z ∈ Lc k E c ↔
    z ∈ IntegralAtExpansions (ExpansionsAtNonzeroPoints k E) 1 ∧ z ∈ IntegralAtExpansions (S0 k E) (wE k E ^ c) ∧ z ∈ IntegralAtExpansions (ExpansionsAtInfinity k E) ((wE k E)⁻¹ ^ c) := by
  simp [Lc, and_assoc]

theorem tA_mem_OL (a : k) : tA a ∈ LaurentValuationRing k := by
  refine add_mem (aM_mem a) (mem_laurentValuationRing_iff_coeff.2 fun n hn => ?_)
  rw [coeff_single_of_ne (by omega)]

theorem tA_coeff_zero (a : k) : (tA a).coeff 0 = a := by
  rw [tA, HahnSeries.coeff_add, aM_coeff0, coeff_single_of_ne (by omega), add_zero]

theorem dL_tA_eq_one (a : k) : dL (tA a) = 1 := by
  rw [tA, map_add, Derivation.map_algebraMap, zero_add]
  ext n
  rw [coeff_dL, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · rw [coeff_single_of_ne (by omega), if_neg h, mul_zero]

theorem map_wE_inv_mem_OL {ι : E →ₐ[k] LaurentSeries k} (h : ι ∈ ExpansionsAtInfinity k E) : ι (wE k E)⁻¹ ∈ LaurentValuationRing k := by
  refine mem_of_order ?_
  have : ι (wE k E) ≠ 0 := ι_ne wE_ne_zero
  rw [map_inv₀, order_inv' this]
  have : (ι (wE k E)).order < 0 := h
  omega

theorem S0_mem {ι : E →ₐ[k] LaurentSeries k} (h : ι ∈ S0 k E) : ι (wE k E) ∈ LaurentValuationRing k := mem_of_pos h

theorem Sa_mem {ι : E →ₐ[k] LaurentSeries k} (h : ι ∈ ExpansionsAtNonzeroPoints k E) : ι (wE k E) ∈ LaurentValuationRing k := by
  obtain ⟨a, _, h⟩ := h; rw [h]; exact tA_mem_OL a

theorem Lc_mono {c d : ℕ} (h : c ≤ d) : Lc k E c ≤ Lc k E d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_Lc.1 hz
  refine mem_Lc.2 ⟨h1, ?_, ?_⟩
  · rw [_root_.pow_add]; refine mem_Rg_mul_of_mem h2 fun ι hι => ?_
    rw [map_pow]; exact pow_mem (S0_mem hι) d
  · rw [_root_.pow_add]; refine mem_Rg_mul_of_mem h3 fun ι hι => ?_
    rw [map_pow]; exact pow_mem (map_wE_inv_mem_OL hι) d

theorem Lc_mul {c d : ℕ} {z z' : E} (h : z ∈ Lc k E c) (h' : z' ∈ Lc k E d) : z * z' ∈ Lc k E (c + d) := by
  obtain ⟨h1, h2, h3⟩ := mem_Lc.1 h
  obtain ⟨h1', h2', h3'⟩ := mem_Lc.1 h'
  refine mem_Lc.2 ⟨?_, ?_, ?_⟩
  · simpa using mul_mem_integralAtExpansions h1 h1'
  · rw [_root_.pow_add]; exact mul_mem_integralAtExpansions h2 h2'
  · rw [_root_.pow_add]; exact mul_mem_integralAtExpansions h3 h3'

theorem Lc_aut {c : ℕ} {z : E} (g : E →ₐ[k] E) (hg : g (wE k E) = wE k E) (h : z ∈ Lc k E c) :
    g z ∈ Lc k E c := by
  obtain ⟨h1, h2, h3⟩ := mem_Lc.1 h
  refine mem_Lc.2 ⟨map_mem_Rg_of_fixed g (map_one g) ?_ h1, map_mem_Rg_of_fixed g (by rw [map_pow, hg]) ?_ h2,
    map_mem_Rg_of_fixed g (by rw [map_pow, map_inv₀, hg]) ?_ h3⟩
  · rintro ι ⟨a, ha, h⟩; exact ⟨a, ha, by rw [AlgHom.comp_apply, hg, h]⟩
  · intro ι hι; show 0 < ((ι.comp g) (wE k E)).order; rw [AlgHom.comp_apply, hg]; exact hι
  · intro ι hι; show ((ι.comp g) (wE k E)).order < 0; rw [AlgHom.comp_apply, hg]; exact hι

variable [Algebra.IsSeparable (RatFunc k) E]

theorem deriv_ne_zero_and_orderTop_div_deriv {W : LaurentSeries k} (hW : W ≠ 0) (h0 : W.order ≠ 0) :
    dL W ≠ 0 ∧ (W / dL W).orderTop = 1 := by
  have h1 := orderTop_dL hW h0
  have h2 : dL W ≠ 0 := by
    intro h; rw [h, orderTop_zero] at h1; exact WithTop.top_ne_coe h1
  refine ⟨h2, ?_⟩
  have h3 : (dL W).order = W.order - 1 := by
    have := order_eq_orderTop_of_ne_zero h2
    rw [h1] at this
    exact_mod_cast this
  have h4 : W / dL W ≠ 0 := div_ne_zero hW h2
  rw [← order_eq_orderTop_of_ne_zero h4, div_eq_mul_inv, order_mul hW (inv_ne_zero h2), order_inv' h2, h3]
  norm_cast
  ring

theorem Stab_ord {D : Derivation k E E} (hD : D (wE k E) = wE k E) {ι : E →ₐ[k] LaurentSeries k}
    (h0 : (ι (wE k E)).order ≠ 0) (x : E) (hx : ι x ∈ LaurentValuationRing k) : ι (D x) ∈ LaurentValuationRing k := by
  obtain ⟨h1, h2⟩ := deriv_ne_zero_and_orderTop_div_deriv (ι_ne (ι := ι) wE_ne_zero) h0
  rw [form hD ι h1 x]
  have := op_mem h2 hx
  refine mem_laurentValuationRing.2 (le_trans ?_ this)
  simp

theorem Stab_a {D : Derivation k E E} (hD : D (wE k E) = wE k E) {ι : E →ₐ[k] LaurentSeries k}
    (h0 : ι ∈ ExpansionsAtNonzeroPoints k E) (x : E) (hx : ι x ∈ LaurentValuationRing k) : ι (D x) ∈ LaurentValuationRing k := by
  obtain ⟨a, _, h⟩ := h0
  have h1 : dL (ι (wE k E)) = 1 := by rw [h, dL_tA_eq_one]
  rw [form hD ι (by rw [h1]; exact one_ne_zero) x, h1, div_one, h]
  exact mul_mem (tA_mem_OL a) (dL_mem_OL_of_mem hx)

theorem Lc_D {D : Derivation k E E} (hD : D (wE k E) = wE k E) {c : ℕ} {z : E} (h : z ∈ Lc k E c) :
    D z ∈ Lc k E c := by
  obtain ⟨h1, h2, h3⟩ := mem_Lc.1 h
  have hw : IsEig D (wE k E) := ⟨wE_ne_zero, 1, by simp [hD]⟩
  refine mem_Lc.2 ⟨derivation_mem_Rg isEig_one (fun ι hι => Stab_a hD hι) h1,
    derivation_mem_Rg (hw.pow c) (fun ι hι => Stab_ord hD (ne_of_gt hι)) h2,
    derivation_mem_Rg (hw.inv.pow c) (fun ι hι => Stab_ord hD (ne_of_lt hι)) h3⟩

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E]

theorem pw (p : k[X]) : algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) p) = aeval (wE k E) p := by
  rw [wE, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem expansion_aeval_variable (ι : E →ₐ[k] LaurentSeries k) (p : k[X]) :
    ι (aeval (wE k E) p) = aeval (ι (wE k E)) p := (aeval_algHom_apply ι _ p).symm

theorem Lc_integral (P : (k[X])[X]) (hP : P.Monic) {z : E}
    (hz : eval₂ (aeval (wE k E)).toRingHom z P = 0) : ∃ c, z ∈ Lc k E c := by
  set c := P.support.sup (fun i => (P.coeff i).natDegree) with hc
  have hcb : ∀ i, (P.coeff i).natDegree ≤ c := by
    intro i
    by_cases hi : i ∈ P.support
    · exact Finset.le_sup (f := fun i => (P.coeff i).natDegree) hi
    · rw [notMem_support_iff.1 hi]; simp
  have root : ∀ ι : E →ₐ[k] LaurentSeries k,
      (P.map (aeval (ι (wE k E))).toRingHom).eval (ι z) = 0 := by
    intro ι
    have h1 := congrArg ι.toRingHom hz
    rw [hom_eval₂, map_zero] at h1
    rw [eval_map, ← h1]
    congr 1
    exact RingHom.ext fun p => (expansion_aeval_variable ι p).symm
  have hmonic : ∀ ι : E →ₐ[k] LaurentSeries k, (P.map (aeval (ι (wE k E))).toRingHom).Monic :=
    fun ι => hP.map _
  have intg : ∀ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) ∈ LaurentValuationRing k → ι z ∈ LaurentValuationRing k := by
    intro ι hι
    refine mem_laurentValuationRing_of_root_monic (hmonic ι) (fun i => ?_) (root ι)
    rw [coeff_map]
    exact aeval_mem hι _
  refine ⟨c, mem_Lc.2 ⟨fun ι hι => ?_, fun ι hι => ?_, fun ι hι => ?_⟩⟩
  · rw [one_mul]; exact intg ι (Sa_mem hι)
  · rw [map_mul, map_pow]; exact mul_mem (pow_mem (S0_mem hι) c) (intg ι (S0_mem hι))
  · set W := ι (wE k E) with hW
    set U := ι (wE k E)⁻¹ with hU
    have hUm : U ∈ LaurentValuationRing k := map_wE_inv_mem_OL hι
    have hWU : W * U = 1 := by rw [hW, hU, ← map_mul, mul_inv_cancel₀ wE_ne_zero, map_one]
    set Q := P.map (aeval W).toRingHom with hQ
    have hroot : (Q.scaleRoots (U ^ c)).eval (U ^ c * ι z) = 0 := by
      have := scaleRoots_eval₂_mul (p := Q) (RingHom.id _) (ι z) (U ^ c)
      rw [eval₂_id, eval₂_id, RingHom.id_apply, root ι, mul_zero] at this
      exact this
    rw [map_mul, map_pow]
    refine mem_laurentValuationRing_of_root_monic ((monic_scaleRoots_iff _).2 (hmonic ι)) (fun i => ?_) hroot
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i Q.natDegree with h | h | h
    · obtain ⟨j, hj⟩ : ∃ j, Q.natDegree - i = j + 1 := ⟨Q.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ', ← mul_assoc, coeff_map]
      refine mul_mem ?_ (pow_mem (pow_mem hUm c) j)
      exact aeval_mul_pow_mem hUm hWU _ c (hcb i)
    · rw [h, Nat.sub_self, pow_zero, mul_one, coeff_natDegree, (hmonic ι).leadingCoeff]
      exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact zero_mem _

theorem Lc_union [FiniteDimensional (RatFunc k) E] [Algebra.IsSeparable (RatFunc k) E] (z : E) :
    ∃ f : RatFunc k, f ≠ 0 ∧ ∃ c, algebraMap (RatFunc k) E f * z ∈ Lc k E c := by
  letI := polynomialAlgebraViaRatFunc k E
  haveI : IsScalarTower k[X] (RatFunc k) E := .of_algebraMap_eq' rfl
  have hz0 : Algebra.IsAlgebraic k[X] E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := k[X]) (K := RatFunc k)).2 inferInstance
  have hz : IsAlgebraic k[X] z := Algebra.IsAlgebraic.isAlgebraic z
  obtain ⟨y, hy, hi⟩ := hz.exists_integral_multiple
  obtain ⟨P, hP, h0⟩ := hi
  refine ⟨algebraMap k[X] (RatFunc k) y, by simpa using hy, ?_⟩
  have e : algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) y) * z = y • z := by
    rw [Algebra.smul_def]; rfl
  rw [e]
  refine Lc_integral P hP ?_
  have : (aeval (wE k E)).toRingHom = algebraMap k[X] E := RingHom.ext fun p => (pw p).symm
  rw [this]; exact h0

def VV (k : Type*) [Field k] (c : ℕ) : Submodule k (RatFunc k) :=
  (degreeLT k (3 * c + 1)).map
    ((LinearMap.mulRight k (((RatFunc.X : RatFunc k) ^ c)⁻¹)) ∘ₗ
      (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap)

instance FiniteDimensional_boundedDegreeRatFuncs (c : ℕ) : FiniteDimensional k (VV k c) := by
  have : Module.Finite k (degreeLT k (3 * c + 1)) :=
    Module.Finite.equiv (degreeLTEquiv k (3 * c + 1)).symm
  exact Module.Finite.map _ _

theorem monic_roots_zero [IsAlgClosed k] {d : k[X]} (hd : d.Monic) (h : ∀ a, d.eval a = 0 → a = 0) :
    ∃ m, d = X ^ m := by
  obtain ⟨q, hq, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd d hd.ne_zero 0
  rw [map_zero, sub_zero] at hq hn
  refine ⟨d.rootMultiplicity 0, ?_⟩
  by_cases hdeg : q.degree = 0
  · obtain ⟨e, rfl⟩ : ∃ e, q = Polynomial.C e := ⟨_, eq_C_of_degree_eq_zero hdeg⟩
    have h1 : d.leadingCoeff = e := by
      rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, leadingCoeff_X, one_pow,
        one_mul, Polynomial.leadingCoeff_C]
    rw [hd.leadingCoeff] at h1
    rw [← h1, map_one, mul_one] at hq; exact hq
  · exfalso
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
    have h2 : d.eval r = 0 := by
      rw [hq, eval_mul, hr.eq_zero, mul_zero]
    have h3 := h r h2
    subst h3
    apply hn
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hr.eq_zero

theorem Lc_rat [IsAlgClosed k] (hSa : ∀ a : k, a ≠ 0 → ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a)
    (h0 : (S0 k E).Nonempty) (hi : (ExpansionsAtInfinity k E).Nonempty) {c : ℕ} {f : RatFunc k}
    (h : algebraMap (RatFunc k) E f ∈ Lc k E c) : f ∈ VV k c := by
  obtain ⟨h1, h2, h3⟩ := mem_Lc.1 h
  set z := algebraMap (RatFunc k) E f with hz
  set n := f.num with hn
  set d := f.denom with hd
  have hd0 : d ≠ 0 := f.denom_ne_zero
  have hfd : f * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) n := by
    have := f.num_div_denom
    rw [div_eq_iff (by simpa using hd0)] at this
    exact this.symm
  have hzd : z * aeval (wE k E) d = aeval (wE k E) n := by
    rw [← pw, ← pw, hz, ← map_mul, hfd]
  obtain ⟨u, v, huv⟩ : IsCoprime n d := f.isCoprime_num_denom
  have hroots : ∀ a, d.eval a = 0 → a = 0 := by
    intro a ha
    by_contra ha0
    obtain ⟨ι, hι⟩ := hSa a ha0
    have hm : ι z ∈ LaurentValuationRing k := by
      have := h1 ι ⟨a, ha0, hι⟩
      rwa [one_mul] at this
    have hW := tA_mem_OL a
    have e1 : ι z * aeval (tA a) d = aeval (tA a) n := by
      rw [← hι, ← expansion_aeval_variable, ← expansion_aeval_variable, ← map_mul, hzd]
    have e2 : (ι z * aeval (tA a) d).coeff 0 = (aeval (tA a) n).coeff 0 := by rw [e1]
    rw [coeff0_mul hm (aeval_mem hW d), aeval_coeff0 hW, aeval_coeff0 hW, tA_coeff_zero, ha, mul_zero] at e2
    have e3 := congrArg (eval a) huv
    rw [eval_add, eval_mul, eval_mul, ← e2, ha, eval_one] at e3
    simp at e3
  obtain ⟨m, hm⟩ : ∃ m, d = X ^ m := monic_roots_zero f.monic_denom hroots
  have hzm : z * wE k E ^ m = aeval (wE k E) n := by
    rw [← hzd, hm]; simp
  by_cases hn0 : n = 0
  · have : f = 0 := by rw [← f.num_div_denom, ← hn, hn0]; simp
    rw [this]; exact zero_mem _
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_mul, ← pw] at hzm
    exact hn0 (by simpa using hzm.symm)
  have hmc : m ≤ c := by
    by_contra hlt
    have hlt : c < m := not_le.1 hlt
    obtain ⟨ι, hι⟩ := h0
    have hι' : 0 < (ι (wE k E)).order := hι
    have hn0' : n.eval 0 ≠ 0 := by
      intro h00
      have e3 := congrArg (eval 0) huv
      rw [eval_add, eval_mul, eval_mul, h00, hm, eval_pow, eval_X, zero_pow (by omega)] at e3
      simp at e3
    have ho := order_aeval_pos hι' hn0'
    obtain ⟨j, rfl⟩ : ∃ j, m = c + (j + 1) := ⟨m - c - 1, by omega⟩
    have e1 : ι (wE k E ^ c * z * wE k E ^ (j + 1)) = aeval (ι (wE k E)) n := by
      rw [← expansion_aeval_variable, ← hzm, _root_.pow_add]; congr 1; ring
    have hx := h2 ι hι
    have e2 : (ι (wE k E ^ c * z * wE k E ^ (j + 1))).order = 0 := by rw [e1, ho]
    rw [order_ι_mul (mul_ne_zero (pow_ne_zero _ wE_ne_zero) hz0) (pow_ne_zero _ wE_ne_zero),
      order_ι_pow wE_ne_zero] at e2
    have h5 := zero_le_orderTop_iff.1 (mem_laurentValuationRing.1 hx)
    have h6 : 0 < ((j + 1 : ℕ) : ℤ) * (ι (wE k E)).order := mul_pos (by positivity) hι'
    omega
  have hdeg : n.natDegree ≤ c + m := by
    by_contra hlt
    have hlt : c + m < n.natDegree := not_le.1 hlt
    obtain ⟨ι, hι⟩ := hi
    have hι' : (ι (wE k E)).order < 0 := hι
    have ho := order_aeval_neg hι' hn0
    have e1 : ι ((wE k E)⁻¹ ^ c * z * wE k E ^ (c + m)) = aeval (ι (wE k E)) n := by
      have h7 : (wE k E)⁻¹ ^ c * wE k E ^ c = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ wE_ne_zero, one_pow]
      have e0 : (wE k E)⁻¹ ^ c * z * (wE k E ^ c * wE k E ^ m) = z * wE k E ^ m := by
        calc _ = ((wE k E)⁻¹ ^ c * wE k E ^ c) * (z * wE k E ^ m) := by ring
          _ = _ := by rw [h7, one_mul]
      rw [← expansion_aeval_variable, ← hzm, _root_.pow_add, e0]
    have hx := h3 ι hι
    have e2 : (ι ((wE k E)⁻¹ ^ c * z * wE k E ^ (c + m))).order = n.natDegree * (ι (wE k E)).order := by
      rw [e1, ho]
    rw [order_ι_mul (mul_ne_zero (pow_ne_zero _ (inv_ne_zero wE_ne_zero)) hz0) (pow_ne_zero _ wE_ne_zero),
      order_ι_pow wE_ne_zero] at e2
    have h5 := zero_le_orderTop_iff.1 (mem_laurentValuationRing.1 hx)
    have h6 : ((c + m : ℕ) : ℤ) + 1 ≤ n.natDegree := by exact_mod_cast hlt
    nlinarith
  refine Submodule.mem_map.2 ⟨n * X ^ (c - m), ?_, ?_⟩
  · rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hn0 (pow_ne_zero _ X_ne_zero)),
      natDegree_mul hn0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  · show algebraMap k[X] (RatFunc k) (n * X ^ (c - m)) * ((RatFunc.X : RatFunc k) ^ c)⁻¹ = f
    have hXm : algebraMap k[X] (RatFunc k) d = RatFunc.X ^ m := by
      rw [hm, map_pow, RatFunc.algebraMap_X]
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← hfd, hXm]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmc
    rw [Nat.add_sub_cancel_left, _root_.pow_add]
    have := RatFunc.X_ne_zero (K := k)
    field_simp

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial HahnSeries

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] [IsAlgClosed k] [FiniteDimensional (RatFunc k) E]
  [IsGalois (RatFunc k) E]

theorem Lc_tr (hSa : ∀ a : k, a ≠ 0 → ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a)
    (h0 : (S0 k E).Nonempty) (hi : (ExpansionsAtInfinity k E).Nonempty) {c : ℕ} {x : E} (hx : x ∈ Lc k E c) :
    Algebra.trace (RatFunc k) E x ∈ VV k c := by
  apply Lc_rat hSa h0 hi
  rw [trace_eq_sum_automorphisms]
  refine sum_mem fun g _ => ?_
  refine Lc_aut (((g.restrictScalars k : E ≃ₐ[k] E)) : E →ₐ[k] E) ?_ hx
  show g (wE k E) = wE k E
  rw [wE, g.commutes]

theorem Lc_fd (hSa : ∀ a : k, a ≠ 0 → ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a)
    (h0 : (S0 k E).Nonempty) (hi : (ExpansionsAtInfinity k E).Nonempty) (c : ℕ) : FiniteDimensional k (Lc k E c) := by
  let b := Module.finBasis (RatFunc k) E
  choose f hf c' hc using fun i => Lc_union (k := k) (b i)
  set c0 := Finset.univ.sup c' with hc0
  let s := fun i => algebraMap (RatFunc k) E (f i) * b i
  have hs : ∀ i, s i ∈ Lc k E c0 := fun i => Lc_mono (Finset.le_sup (Finset.mem_univ i)) (hc i)
  let T : E →ₗ[k] RatFunc k := (Algebra.trace (RatFunc k) E).restrictScalars k
  let Φ : Lc k E c →ₗ[k] (_ → VV k (c + c0)) := LinearMap.pi fun i =>
    LinearMap.codRestrict _ ((T ∘ₗ LinearMap.mulRight k (s i)) ∘ₗ (Lc k E c).subtype)
      (fun z => Lc_tr hSa h0 hi (Lc_mul z.2 (hs i)))
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun z hz => ?_)
  have h1 : ∀ i, Algebra.trace (RatFunc k) E ((z : E) * b i) = 0 := by
    intro i
    have h2 : Algebra.trace (RatFunc k) E ((z : E) * s i) = 0 := by
      have := congrArg (fun g => ((g i : VV k (c + c0)) : RatFunc k)) hz
      exact this
    have h3 : (z : E) * s i = f i • ((z : E) * b i) := by
      rw [Algebra.smul_def]; ring
    rw [h3, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (hf i)
  have h4 : ∀ y : E, Algebra.trace (RatFunc k) E ((z : E) * y) = 0 := by
    intro y
    rw [← b.sum_repr y, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, map_smul, h1, smul_zero]
  have h5 := (traceForm_nondegenerate (RatFunc k) E).1 (z : E) (fun y => by
    rw [Algebra.traceForm_apply]; exact h4 y)
  exact Subtype.ext h5

theorem exists_root_generator_of_expansionsAtInfinity (hSa : ∀ a : k, a ≠ 0 → ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a)
    (h0 : (S0 k E).Nonempty) (hi : (ExpansionsAtInfinity k E).Nonempty) :
    ∃ (M : ℕ) (y : E), 0 < M ∧ y ^ M = wE k E ∧
      ∀ T : IntermediateField k E, y ∈ T → ∀ z, z ∈ T := by
  obtain ⟨D, hD⟩ := exD (k := k) (E := E)
  obtain ⟨ι, hι⟩ := id h0
  have hι' : 0 < (ι (wE k E)).order := hι
  obtain ⟨h1, h2⟩ := deriv_ne_zero_and_orderTop_div_deriv (ι_ne (ι := ι) wE_ne_zero) hι'.ne'
  obtain ⟨M, y, hM, hy, hT⟩ := coreC h2 (form hD ι h1) hD wE_ne_zero hι' (Lc k E) (Lc_fd hSa h0 hi)
    (fun c z hz => Lc_D hD hz)
  refine ⟨M, y, hM, hy, fun T hyT z => ?_⟩
  have hw : wE k E ∈ T := by rw [← hy]; exact pow_mem hyT M
  have hp : ∀ p : k[X], aeval (wE k E) p ∈ T := by
    intro p
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => T.smul_mem (pow_mem hw i)
  have hF : ∀ f : RatFunc k, algebraMap (RatFunc k) E f ∈ T := by
    intro f
    rw [← f.num_div_denom, map_div₀, pw, pw]
    exact div_mem (hp _) (hp _)
  obtain ⟨f, hf, c, hc⟩ := Lc_union (k := k) z
  have h3 := hT T hyT c _ hc
  have h4 : z = (algebraMap (RatFunc k) E f)⁻¹ * (algebraMap (RatFunc k) E f * z) := by
    have : algebraMap (RatFunc k) E f ≠ 0 := by simpa using hf
    field_simp
  rw [h4]
  exact mul_mem (inv_mem (hF f)) h3

theorem transcendental_wE : Transcendental k (wE k E) := by
  rw [transcendental_iff]
  intro p hp
  rw [← pw, map_eq_zero] at hp
  exact (RatFunc.algebraMap_injective k) (by rw [hp, map_zero])

theorem fdAdj {x : E} (hF : ∀ f : RatFunc k, algebraMap (RatFunc k) E f ∈ IntermediateField.adjoin k ({x} : Set E)) :
    FiniteDimensional (IntermediateField.adjoin k ({x} : Set E)) E := by
  set T := IntermediateField.adjoin k ({x} : Set E)
  letI : Algebra (RatFunc k) T := ((algebraMap (RatFunc k) E).codRestrict T.toSubfield.toSubring hF).toAlgebra
  haveI : IsScalarTower (RatFunc k) T E := .of_algebraMap_eq' rfl
  exact Module.Finite.of_restrictScalars_finite (RatFunc k) T E

theorem ratMem {T : IntermediateField k E} (hw : wE k E ∈ T) (f : RatFunc k) :
    algebraMap (RatFunc k) E f ∈ T := by
  have hp : ∀ p : k[X], aeval (wE k E) p ∈ T := by
    intro p
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => T.smul_mem (pow_mem hw i)
  rw [← f.num_div_denom, map_div₀, pw, pw]
  exact div_mem (hp _) (hp _)

theorem exι {x : E} (hx : Transcendental k x)
    (hF : ∀ f : RatFunc k, algebraMap (RatFunc k) E f ∈ IntermediateField.adjoin k ({x} : Set E)) :
    ∃ ι : E →ₐ[k] LaurentSeries k, (ι x).order < 0 := by
  have := fdAdj hF
  obtain ⟨v, hv⟩ := AlgebraicCurve.Place.exists_ord_neg_of_transcendental (K := k) x hx
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨φ, -, hφ⟩ := v.exists_algHom_laurentSeries_of_deg_eq_one (EllipticTateModule.FunctionFieldPoleCount.deg1 v) t ht
  exact ⟨φ, by rw [hφ]; exact hv⟩

theorem Si_nonempty : (ExpansionsAtInfinity k E).Nonempty := by
  obtain ⟨ι, h⟩ := exι (k := k) (x := wE k E) transcendental_wE
    (ratMem (IntermediateField.subset_adjoin k _ rfl))
  exact ⟨ι, h⟩

theorem S0_ne : (S0 k E).Nonempty := by
  have hT : Transcendental k (wE k E)⁻¹ := fun h => transcendental_wE (k := k) (E := E) (by simpa using h.inv)
  have hw : wE k E ∈ IntermediateField.adjoin k ({(wE k E)⁻¹} : Set E) := by
    have := inv_mem (IntermediateField.subset_adjoin k ({(wE k E)⁻¹} : Set E) rfl)
    simpa using this
  obtain ⟨ι, h⟩ := exι (k := k) (x := (wE k E)⁻¹) hT (ratMem hw)
  refine ⟨ι, ?_⟩
  have h2 := order_ι_inv (ι := ι) (wE_ne_zero (k := k) (E := E))
  show 0 < (ι (wE k E)).order
  omega

theorem exists_root_generator_of_laurent_expansions (hSa : ∀ a : k, a ≠ 0 → ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a) :
    ∃ (M : ℕ) (y : E), 0 < M ∧ y ^ M = wE k E ∧
      ∀ T : IntermediateField k E, y ∈ T → ∀ z, z ∈ T :=
  exists_root_generator_of_expansionsAtInfinity hSa S0_ne Si_nonempty

end DworkFamily.M.SpectralNormValuationRing
end
end
section

open Polynomial HahnSeries WithZero
open scoped NNReal

noncomputable section
namespace DworkFamily.M.SpectralNormValuationRing

section ex
variable {k 𝕂 Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [NontriviallyNormedField 𝕂]
  [IsUltrametricDist 𝕂] [CompleteSpace 𝕂] [Algebra k 𝕂] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]

theorem exLoc (p1 : ∀ c : k, ‖algebraMap k 𝕂 c‖ ≤ 1)
    (p2 : ∀ f : 𝕂, ‖f‖ ≤ 1 → ∃ c : k, ‖f - algebraMap k 𝕂 c‖ < 1) (a : k) (t : 𝕂) (ht : ‖t‖ < 1)
    (hW : Transcendental k (algebraMap k 𝕂 a + t))
    (E : IntermediateField (RatFunc k) Ω)
    (hin : ∀ O : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ O) →
      algebraMap (RatFunc k) Ω RatFunc.X ∈ O →
      O.valuation (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a) < 1 →
      ∀ g : Ω ≃ₐ[RatFunc k] Ω, (∀ z, g z ∈ O ↔ z ∈ O) → (∀ z ∈ O, O.valuation (g z - z) < 1) →
      ∀ e ∈ E, g e = e) :
    ∃ ι : E →ₐ[k] 𝕂, ι (algebraMap (RatFunc k) E RatFunc.X) = algebraMap k 𝕂 a + t := by
  set W := algebraMap k 𝕂 a + t with hWd
  have inj : Function.Injective (aeval W : k[X] →ₐ[k] 𝕂) := transcendental_iff_injective.1 hW
  let ψ : RatFunc k →ₐ[k] 𝕂 := IsFractionRing.liftAlgHom (K := RatFunc k) inj
  have hψ : ψ RatFunc.X = W := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp
  letI : Algebra (RatFunc k) 𝕂 := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) 𝕂 := .of_algebraMap_eq' ψ.comp_algebraMap.symm
  let j : Ω →ₐ[RatFunc k] AlgebraicClosure 𝕂 := IsAlgClosed.lift
  letI : Algebra Ω (AlgebraicClosure 𝕂) := j.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc k) Ω (AlgebraicClosure 𝕂) := .of_algebraMap_eq' j.comp_algebraMap.symm
  haveI : CharZero 𝕂 := charZero_of_injective_algebraMap (algebraMap k 𝕂).injective
  haveI : IsGalois 𝕂 (AlgebraicClosure 𝕂) := IsAlgClosure.isGalois 𝕂 _
  have hjw : ∀ e : Ω, algebraMap Ω (AlgebraicClosure 𝕂) e = j e := fun _ => rfl
  have hbot : ∀ e : E, ∃ f : 𝕂, algebraMap 𝕂 (AlgebraicClosure 𝕂) f = algebraMap Ω _ (e : Ω) := by
    intro e
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := 𝕂) (K := AlgebraicClosure 𝕂)
      (algebraMap Ω (AlgebraicClosure 𝕂) (e : Ω))).2 (fun σ => fixLoc p1 p2 a t ht hψ E hin σ e.2)
  let ιf : E → 𝕂 := fun e => (hbot e).choose
  have hs : ∀ e, algebraMap 𝕂 (AlgebraicClosure 𝕂) (ιf e) = algebraMap Ω _ (e : Ω) :=
    fun e => (hbot e).choose_spec
  have hinj := (algebraMap 𝕂 (AlgebraicClosure 𝕂)).injective
  have hk : ∀ c : k, algebraMap Ω (AlgebraicClosure 𝕂) (algebraMap k Ω c) =
      algebraMap 𝕂 (AlgebraicClosure 𝕂) (algebraMap k 𝕂 c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) Ω,
      ← IsScalarTower.algebraMap_apply (RatFunc k) Ω (AlgebraicClosure 𝕂),
      IsScalarTower.algebraMap_apply (RatFunc k) 𝕂 (AlgebraicClosure 𝕂),
      ← IsScalarTower.algebraMap_apply k (RatFunc k) 𝕂]
  let ι : E →ₐ[k] 𝕂 :=
    { toFun := ιf
      map_one' := hinj (by rw [hs]; simp)
      map_mul' := fun x y => hinj (by rw [map_mul, hs, hs, hs]; simp)
      map_zero' := hinj (by rw [hs]; simp)
      map_add' := fun x y => hinj (by rw [map_add, hs, hs, hs]; simp)
      commutes' := fun c => hinj (by
        show algebraMap 𝕂 _ (ιf (algebraMap k E c)) = _
        rw [hs, ← hk]; rfl) }
  refine ⟨ι, hinj ?_⟩
  show algebraMap 𝕂 _ (ιf _) = _
  rw [hs]
  show algebraMap Ω (AlgebraicClosure 𝕂) (algebraMap (RatFunc k) Ω RatFunc.X) = _
  rw [← IsScalarTower.algebraMap_apply (RatFunc k) Ω (AlgebraicClosure 𝕂),
    IsScalarTower.algebraMap_apply (RatFunc k) 𝕂 (AlgebraicClosure 𝕂)]
  congr 1

end ex

section lau
variable {k : Type} [Field k]

@[reducible] def rkL (k : Type) [Field k] : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).RankOne :=
  haveI : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsRankOneDiscrete :=
    inferInstanceAs ((PowerSeries.idealX k).valuation (LaurentSeries k)).IsRankOneDiscrete
  Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two

attribute [local instance] rkL

@[reducible] def nfL (k : Type) [Field k] : NontriviallyNormedField (LaurentSeries k) :=
  Valued.toNontriviallyNormedField (L := LaurentSeries k) (Γ₀ := ℤᵐ⁰)

attribute [local instance] nfL

example : IsUltrametricDist (LaurentSeries k) := inferInstance
example : CompleteSpace (LaurentSeries k) := inferInstance
example : Field (LaurentSeries k) := inferInstance
example : (inferInstance : Field (LaurentSeries k)) = (nfL k).toNormedField.toField := rfl

theorem norm_le_one_iff_mem_laurentValuationRing {f : LaurentSeries k} : ‖f‖ ≤ 1 ↔ f ∈ LaurentValuationRing k := by
  rw [Valued.toNormedField.norm_le_one_iff, mem_laurentValuationRing_iff_coeff]
  have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := f)
  simpa using this

theorem laurentSeries_norm_lt_one_of_coeff {f : LaurentSeries k} (h : ∀ n : ℤ, n < 1 → f.coeff n = 0) : ‖f‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 1) (f := f)).2 h
  exact lt_of_le_of_lt this (by rw [← exp_zero, exp_lt_exp]; omega)

variable [CharZero k] [IsAlgClosed k]

theorem transcendental_localExpansion (a : k) : Transcendental k (tA a) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  obtain ⟨q, hq, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 a
  have hqa : q.eval a ≠ 0 := fun h => hn (dvd_iff_isRoot.2 h)
  rw [hq, map_mul, map_pow, map_sub, aeval_X, aeval_C] at hp
  rcases mul_eq_zero.1 hp with h | h
  · have h1 : tA a - algebraMap k _ a = HahnSeries.single 1 1 := by rw [tA]; ring
    rw [h1] at h
    have h2 : (HahnSeries.single 1 1 : LaurentSeries k) ≠ 0 := by simp
    exact pow_ne_zero _ h2 h
  · have := aeval_coeff0 (tA_mem_OL a) q
    rw [h, tA_coeff_zero] at this
    exact hqa (by simpa using this.symm)

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]

theorem hSa_of (E : IntermediateField (RatFunc k) Ω)
    (hin : ∀ a : k, a ≠ 0 → ∀ O : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ O) →
      algebraMap (RatFunc k) Ω RatFunc.X ∈ O →
      O.valuation (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a) < 1 →
      ∀ g : Ω ≃ₐ[RatFunc k] Ω, (∀ z, g z ∈ O ↔ z ∈ O) → (∀ z ∈ O, O.valuation (g z - z) < 1) →
      ∀ e ∈ E, g e = e) (a : k) (ha : a ≠ 0) :
    ∃ ι : E →ₐ[k] LaurentSeries k, ι (wE k E) = tA a := by
  have p1 : ∀ c : k, ‖algebraMap k (LaurentSeries k) c‖ ≤ 1 := fun c => norm_le_one_iff_mem_laurentValuationRing.2 (aM_mem c)
  have p2 : ∀ f : LaurentSeries k, ‖f‖ ≤ 1 → ∃ c : k, ‖f - algebraMap k (LaurentSeries k) c‖ < 1 := by
    intro f hf
    refine ⟨f.coeff 0, laurentSeries_norm_lt_one_of_coeff fun n hn => ?_⟩
    rw [HahnSeries.coeff_sub]
    rcases (show n ≤ 0 by omega).lt_or_eq with h | rfl
    · rw [mem_laurentValuationRing_iff_coeff.1 (norm_le_one_iff_mem_laurentValuationRing.1 hf) n h, aM, coeff_single_of_ne h.ne, sub_zero]
    · rw [aM_coeff0, sub_self]
  have ht : ‖(HahnSeries.single 1 1 : LaurentSeries k)‖ < 1 := laurentSeries_norm_lt_one_of_coeff fun n hn => by
    rw [coeff_single_of_ne (by omega)]
  exact exLoc p1 p2 a _ ht (transcendental_localExpansion a) E (hin a ha)

end lau

end DworkFamily.M.SpectralNormValuationRing
end
end
