import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.LinearFunctionalChoice
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KernelSubfield

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_algebraMap_eq_one₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) (b : Ω)
    (hb : b ≠ 0) : V.1.valuation (algebraMap Ω C.F b) = 1 := by
  have e : algebraMap Ω C.F b * algebraMap Ω C.F b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  have v1 := (V.1.valuation_le_one_iff _).2 (V.2.1 b)
  have v2 := (V.1.valuation_le_one_iff _).2 (V.2.1 b⁻¹)
  have v3 := congrArg V.1.valuation e
  rw [map_mul, map_one] at v3
  refine le_antisymm v1 ?_
  have := mul_le_mul_right v2 (V.1.valuation (algebraMap Ω C.F b))
  rwa [v3, mul_one] at this

theorem placeValue_zero_of_valuation_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    (x : C.F) (hx : V.1.valuation x < 1) : C.vl V x = 0 := by
  have h : ∃ a : Ω, V.1.valuation (x - algebraMap Ω C.F a) < 1 := ⟨0, by simpa using hx⟩
  unfold Cv.vl
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  by_contra hne
  have h1 : V.1.valuation (algebraMap Ω C.F (Classical.choose h)) < 1 := by
    have : algebraMap Ω C.F (Classical.choose h) = x - (x - algebraMap Ω C.F (Classical.choose h)) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hs)
  rw [valuation_algebraMap_eq_one₄ C V _ hne] at h1
  exact lt_irrefl _ h1

theorem valuation_eq_one_of_placeValue_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    (x : C.F) (hx : x ∈ V.1) (hv : C.vl V x ≠ 0) : V.1.valuation x = 1 := by
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 hx) ?_
  by_contra hc
  exact hv (placeValue_zero_of_valuation_lt_one C V x (not_le.mp hc))

theorem curve_value_smul_add (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (r : Ω) (x y : C.F) (hx : x ∈ V.1) (hy : y ∈ V.1) :
    C.vl V (r • x + y) = r * C.vl V x + C.vl V y := by
  obtain ⟨t, -, -, hτ⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  obtain ⟨-, hlin, -, hvl⟩ := laurentExpansion_Cf_holds p K k Ω hp hU C hC V _ hτ
  have hm : r • x + y ∈ V.1 := by
    rw [Algebra.smul_def]; exact V.1.add_mem _ _ (V.1.mul_mem _ _ (V.2.1 r) hx) hy
  rw [hvl _ hm, hvl x hx, hvl y hy, hlin]

theorem frobenius_finsupp_sum_smul_pow_char {F Ω : Type} [Field F] [Field Ω] [Algebra Ω F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (w : F →₀ Ω) :
    (w.sum (fun x r => r • x)) ^ p = w.sum (fun x r => r ^ p • x ^ p) := by
  rw [Finsupp.sum, sum_pow_char]
  exact Finset.sum_congr rfl fun x _ => smul_pow _ _ _

end PadicSections.G.Mv
