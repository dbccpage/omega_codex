import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LaurentResidues

namespace PadicSections
namespace V

open B HahnSeries

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}

theorem expansion_coeff_of_approx_const_add_uniformizer (hE : IsLaurentExpansionAt V t φ) {θ : F} {c : k} {M : ℕ}
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M) (m : ℤ) (hm : m < M) :
    (φ θ).coeff m = (if m = 0 then c else 0) + (if m = 1 then 1 else 0) := by
  have ht0 := uniformizer_ne_zero_of_expansion hE
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
  have ha : (θ - algebraMap k F c - t) * t ^ (-(M : ℤ)) ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀, zpow_neg, zpow_natCast]
    calc V.1.valuation (θ - algebraMap k F c - t) * (V.1.valuation t ^ M)⁻¹
        ≤ V.1.valuation t ^ M * (V.1.valuation t ^ M)⁻¹ := mul_le_mul_left hθ _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hvt)
  have h1 : (φ (θ - algebraMap k F c - t)).coeff m = 0 :=
    (mul_zpow_neg_mem_iff_coeff_eq_zero hE _ M).1 ha m hm
  have h2 : φ θ = algebraMap k (LaurentSeries k) c + LaurentSeriesX + φ (θ - algebraMap k F c - t) := by
    rw [map_sub, map_sub, AlgHom.commutes, hE.2.1]; ring
  have hC : ((algebraMap k (LaurentSeries k)) c).coeff m = if m = 0 then c else 0 := by
    rw [LaurentSeries.algebraMap_apply, C_apply, coeff_single]
    split_ifs <;> rfl
  rw [h2, coeff_add, coeff_add, h1, add_zero, hC, LaurentSeriesX, coeff_single]
  simp

theorem valuation_derivative_sub_one_lt_one (hE : IsLaurentExpansionAt V t φ) {θ u : F} {c : k} {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M)
    (hc : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ θ).coeff (n + 1)) :
    V.1.valuation (u - 1) < 1 := by
  have ht0 := uniformizer_ne_zero_of_expansion hE
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
  have hb : (u - 1) * t ^ (-(1 : ℤ)) ∈ V.1 := by
    refine (mul_zpow_neg_mem_iff_coeff_eq_zero hE _ _).2 fun n hn => ?_
    rw [map_sub, map_one, HahnSeries.coeff_sub, hc, expansion_coeff_of_approx_const_add_uniformizer hE hθ (n + 1) (by omega),
      coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = -1
      · subst h1; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg h0]; simp
  have hv := (V.1.valuation_le_one_iff _).2 hb
  rw [map_mul, map_zpow₀, zpow_neg, zpow_one] at hv
  have : V.1.valuation (u - 1) ≤ V.1.valuation t := by
    have := mul_le_mul_left hv (V.1.valuation t)
    rwa [mul_assoc, inv_mul_cancel₀ hvt, mul_one, one_mul] at this
  exact lt_of_le_of_lt this hE.1.1

theorem valuation_eq_one_of_sub_one_lt_one₅ {u : F} (h : V.1.valuation (u - 1) < 1) :
    V.1.valuation u = 1 := by
  have := Valuation.map_one_add_of_lt _ h
  rwa [add_sub_cancel] at this

theorem regular_of_smul_differential_eq {y w u θ : F} (hdt : O.dd (k := k) t ≠ 0)
    (hθ : O.dd (k := k) θ = u • O.dd (k := k) t) (hu : V.1.valuation u = 1) (hw : w ∈ V.1)
    (h : y • O.dd (k := k) θ = w • O.dd (k := k) t) : y ∈ V.1 := by
  rw [hθ, smul_smul] at h
  have h2 : y * u = w := smul_left_injective F hdt h
  have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu; exact zero_ne_one hu
  have : y = w * u⁻¹ := by rw [← h2]; field_simp
  rw [this]
  refine V.1.mul_mem _ _ hw ?_
  rw [← V.1.valuation_le_one_iff, map_inv₀, hu, inv_one]

end

end V
end PadicSections
