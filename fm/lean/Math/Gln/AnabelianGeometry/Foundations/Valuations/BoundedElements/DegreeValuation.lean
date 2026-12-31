import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.TotalDegreeValuation

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements PadicSections.G.MinpolyDegreeBoundStatements

def vDeg (p d : ℕ) [Fact p.Prime] : Valuation (Ap p d) (WithZero (Multiplicative ℤ)) where
  toFun a := if a = 0 then 0 else ((Multiplicative.ofAdd (a.totalDegree : ℤ) : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, mul_ne_zero ha hb, if_false, MvPolynomial.totalDegree_mul_of_isDomain ha hb]
    rw [← WithZero.coe_mul, ← ofAdd_add]
    push_cast; rfl
  map_add_le_max' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases hab : a + b = 0
    · simp [hab]
    simp only [ha, hb, hab, if_false]
    have h1 := MvPolynomial.totalDegree_add a b
    rcases le_total a.totalDegree b.totalDegree with h | h
    · refine le_max_of_le_right ?_
      rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      exact_mod_cast h1.trans (max_le h le_rfl)
    · refine le_max_of_le_left ?_
      rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      exact_mod_cast h1.trans (max_le le_rfl h)

theorem degreeValuation_of_ne_zero (p d : ℕ) [Fact p.Prime] (a : Ap p d) (ha : a ≠ 0) :
    vDeg p d a = ((Multiplicative.ofAdd (a.totalDegree : ℤ) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) := by
  simp [vDeg, ha]

theorem nonZeroDivisors_le_degreeValuation_supp_primeCompl (p d : ℕ) [Fact p.Prime] :
    nonZeroDivisors (Ap p d) ≤ (vDeg p d).supp.primeCompl := by
  intro a ha
  change a ∉ (vDeg p d).supp
  rw [Valuation.mem_supp_iff, degreeValuation_of_ne_zero p d a (nonZeroDivisors.ne_zero ha)]
  exact WithZero.coe_ne_zero

def vR (p d : ℕ) [Fact p.Prime] : Valuation (MvRatFuncZMod p d) (WithZero (Multiplicative ℤ)) :=
  (vDeg p d).extendToLocalization (nonZeroDivisors_le_degreeValuation_supp_primeCompl p d) (MvRatFuncZMod p d)

theorem totalDegree_le_of_valuation_le (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] :
    ∃ V : ValuationSubring k, ∀ a b : Ap p d, a ≠ 0 → b ≠ 0 →
      V.valuation (mvPolynomialToExtensionField p d k a) ≤ V.valuation (mvPolynomialToExtensionField p d k b) →
      a.totalDegree ≤ b.totalDegree := by
  let O := (vR p d).valuationSubring
  let f : O →+* k := (algebraMap (MvRatFuncZMod p d) k).comp O.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨V, ?_⟩
  intro a b ha hb hle
  have hinj := IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)
  have ha' : algebraMap (Ap p d) (MvRatFuncZMod p d) a ≠ 0 := fun h => ha (hinj (by rw [h, map_zero]))
  have hb' : algebraMap (Ap p d) (MvRatFuncZMod p d) b ≠ 0 := fun h => hb (hinj (by rw [h, map_zero]))
  rw [ValuationSubring.valuation_le_iff] at hle
  obtain ⟨c, hc⟩ := hle
  set r : MvRatFuncZMod p d := algebraMap (Ap p d) (MvRatFuncZMod p d) a / algebraMap (Ap p d) (MvRatFuncZMod p d) b with hr
  have hr0 : r ≠ 0 := div_ne_zero ha' hb'
  have hcr : (c : k) = algebraMap (MvRatFuncZMod p d) k r := by
    have hbk : mvPolynomialToExtensionField p d k b ≠ 0 := by
      intro h; apply hb'; exact (algebraMap (MvRatFuncZMod p d) k).injective (by rw [map_zero]; exact h)
    rw [hr, map_div₀]
    change (c : k) = mvPolynomialToExtensionField p d k a / mvPolynomialToExtensionField p d k b
    rw [← hc, mul_div_cancel_right₀ _ hbk]
  have hrO : r ∈ O := by
    by_contra hrn
    have hinv : r⁻¹ ∈ O := (O.mem_or_inv_mem r).resolve_left hrn
    let x : O := ⟨r⁻¹, hinv⟩
    have hu : IsUnit (f.codRestrict V.toSubring hV x) := by
      have e1 : algebraMap (MvRatFuncZMod p d) k r⁻¹ * (c : k) = 1 := by
        rw [hcr, ← map_mul, inv_mul_cancel₀ hr0, map_one]
      exact ⟨⟨_, ⟨c, c.2⟩, Subtype.ext e1, Subtype.ext (by rw [mul_comm] at e1; exact e1)⟩, rfl⟩
    have hxu : IsUnit x := hloc.map_nonunit x hu
    obtain ⟨y, hy⟩ := hxu.exists_right_inv
    have hy' : (y : MvRatFuncZMod p d) = r := by
      have := congrArg Subtype.val hy
      change r⁻¹ * (y : MvRatFuncZMod p d) = 1 at this
      field_simp at this
      exact this
    exact hrn (hy' ▸ y.2)
  have hv : vR p d r ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hrO
  rw [hr, map_div₀] at hv
  simp only [vR, Valuation.extendToLocalization_apply_map_apply] at hv
  rw [degreeValuation_of_ne_zero p d a ha, degreeValuation_of_ne_zero p d b hb] at hv
  have hv2 := (div_le_one₀ (WithZero.zero_lt_coe _)).mp hv
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hv2
  exact_mod_cast hv2

theorem boundedPolynomialTotalDegree_holds : BoundedPolynomialTotalDegree := by
  intro p _ d k _ _ a D hbd
  classical
  by_cases ha : a = 0
  · rw [ha, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  obtain ⟨V, hV⟩ := totalDegree_le_of_valuation_le p d k
  obtain ⟨γ, hγ, hle⟩ := hbd V
  simp only [standardBoundingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with rfl | ⟨j, rfl⟩
  · have h1 := hV a 1 ha one_ne_zero (by rw [map_one]; exact hle)
    rw [MvPolynomial.totalDegree_one] at h1
    omega
  · have h1 := hV a (MvPolynomial.X j ^ D) ha (pow_ne_zero _ (MvPolynomial.X_ne_zero j))
      (by rw [map_pow]; exact hle)
    rwa [MvPolynomial.totalDegree_X_pow] at h1

end PadicSections.G.TotalDegreeValuation
