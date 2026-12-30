import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_le_zpow_succ_of_lt_zpow₂ {V : C.CurvePlace₂} {t : C.F} (hu : B.IsUnif V t) (w : C.F) (k : ℤ)
    (h : V.1.valuation w < V.1.valuation t ^ k) : V.1.valuation w ≤ V.1.valuation t ^ (k + 1) := by
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V hu
  have hk : 0 < V.1.valuation t ^ k := zero_lt_iff.2 (zpow_ne_zero _ ht0)
  have hy : V.1.valuation (w / t ^ k) < 1 := by
    rw [map_div₀, map_zpow₀, div_lt_one₀ hk]; exact h
  have hy' := hu.2 _ hy
  rw [map_div₀, map_zpow₀, div_le_iff₀ hk] at hy'
  rw [zpow_add_one₀ ht0, mul_comm]; exact hy'

theorem ge_pred {V : C.CurvePlace₂} {t : C.F} (hu : B.IsUnif V t) (w : C.F) (k : ℤ)
    (h : ¬ V.1.valuation w ≤ V.1.valuation t ^ k) : V.1.valuation t ^ (k - 1) ≤ V.1.valuation w := by
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V hu
  push_neg at h
  have hw : 0 < V.1.valuation w := lt_of_le_of_lt zero_le' h
  have hy : V.1.valuation (t ^ k / w) < 1 := by
    rw [map_div₀, map_zpow₀, div_lt_one₀ hw]; exact h
  have hy' := hu.2 _ hy
  rw [map_div₀, map_zpow₀, div_le_iff₀ hw] at hy'
  have e : V.1.valuation t ^ k = V.1.valuation t ^ (k - 1) * V.1.valuation t := by
    rw [← zpow_add_one₀ ht0]; simp
  rw [e, mul_comm (V.1.valuation t)] at hy'
  exact le_of_mul_le_mul_right hy' (zero_lt_iff.2 ht0)

theorem eq_zero_of_forall_laurentCoeff_eq_zero (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (hu : B.IsUnif V t) (x : C.F)
    (h : ∀ j, C.cf V t j x = 0) : x = 0 := by
  by_contra hx
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V hu
  obtain ⟨a, ha, -⟩ := (hc V t hu).1 x⁻¹
  have hcfx := laurentCoeff_eq_of_isExp hc hu ha
  obtain ⟨M, hM, -⟩ := ha
  have h1 : V.1.valuation x⁻¹ ≤ V.1.valuation t ^ (-M) := by
    refine ((hc V t hu).2.2.1 x⁻¹ M).2 fun j hj => ?_
    rw [hcfx j]
    exact hM j hj
  have h2 : V.1.valuation x ≤ V.1.valuation t ^ (-(-M - 1)) :=
    ((hc V t hu).2.2.1 x (-M - 1)).2 fun j _ => h j
  have h3 : V.1.valuation x * V.1.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h4 := mul_le_mul' h2 h1
  rw [h3, ← zpow_add₀ ht0] at h4
  have : -(-M - 1) + -M = (1 : ℤ) := by ring
  rw [this, zpow_one] at h4
  exact absurd (lt_of_le_of_lt h4 hu.1) (lt_irrefl _)

theorem exists_leading_laurentCoeff_ne_zero (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (hu : B.IsUnif V t) {z : C.F}
    (hz : z ≠ 0) : ∃ m, C.cf V t m z ≠ 0 ∧ ∀ j, m < j → C.cf V t j z = 0 := by
  obtain ⟨a, ha, -⟩ := (hc V t hu).1 z
  obtain ⟨M, hM, hE⟩ := ha
  have hcf : ∀ j, C.cf V t j z = a j := laurentCoeff_eq_of_isExp hc hu ⟨M, hM, hE⟩
  have hne : ∃ j, C.cf V t j z ≠ 0 := by
    by_contra hn; push_neg at hn
    exact hz (eq_zero_of_forall_laurentCoeff_eq_zero hc hu z hn)
  have hbd : ∃ b : ℤ, ∀ j, C.cf V t j z ≠ 0 → j ≤ b := by
    refine ⟨M, fun j hj => ?_⟩
    by_contra hj'; push_neg at hj'
    exact hj (by rw [hcf]; exact hM j hj')
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  refine ⟨m, hm, fun j hj => ?_⟩
  by_contra hj'
  exact absurd (hmax j hj') (not_le.2 hj)

end Cv

end PadicSections.G.ThetaVarieties
