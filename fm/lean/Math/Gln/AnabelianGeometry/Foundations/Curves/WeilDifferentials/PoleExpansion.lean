import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.TailVanishing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem linearMap_single_const_mul {om : (B.HPlace k L → L) →ₗ[k] k} (y : B.HPlace k L) (r : k) (v : L) :
    om (Pi.single y (algebraMap k L r * v)) = r * om (Pi.single y v) := by
  rw [← Algebra.smul_def, Pi.single_smul, map_smul, smul_eq_mul]

theorem linearMap_single_finset_sum (om : (B.HPlace k L → L) →ₗ[k] k) (y : B.HPlace k L) {ι : Type} (s : Finset ι)
    (F : ι → L) : om (Pi.single y (∑ j ∈ s, F j)) = ∑ j ∈ s, om (Pi.single y (F j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.single_add, map_add, ih]

theorem div_sub_eq_neg_geom_sum_add (X B f : L) (hB : B ≠ 0) (hXB : X - B ≠ 0) (M : ℕ) :
    f / (X - B) = -(∑ j ∈ Finset.range M, (B ^ (j + 1))⁻¹ * (f * X ^ j)) + f * (X ^ M / (B ^ M * (X - B))) := by
  have hg := geom_sum_mul (X / B) M
  have key : (∑ j ∈ Finset.range M, (B ^ (j + 1))⁻¹ * (f * X ^ j)) * (X - B) = f * (X ^ M / B ^ M - 1) := by
    have e1 : (∑ j ∈ Finset.range M, (B ^ (j + 1))⁻¹ * (f * X ^ j)) * (X - B) =
        f * ((∑ j ∈ Finset.range M, (X / B) ^ j) * (X / B - 1)) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [div_pow]
      field_simp
      ring
    rw [e1, hg, div_pow]
  rw [div_eq_iff hXB, add_mul, neg_mul, key]
  field_simp
  ring

theorem pole_id (T C f : L) (hT : T ≠ 0) (hTC : T - C ≠ 0) (M : ℕ) :
    f / (T - C) = (∑ j ∈ Finset.range M, C ^ j * (f * T⁻¹ ^ (j + 1))) + f * (C ^ M * T⁻¹ ^ M / (T - C)) := by
  have hg := geom_sum_mul (C / T) M
  have key : (∑ j ∈ Finset.range M, C ^ j * (f * T⁻¹ ^ (j + 1))) * (T - C) = f * (1 - (C / T) ^ M) := by
    have e1 : (∑ j ∈ Finset.range M, C ^ j * (f * T⁻¹ ^ (j + 1))) * (T - C) =
        -(f * ((∑ j ∈ Finset.range M, (C / T) ^ j) * (C / T - 1))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [inv_pow, div_pow]
      field_simp
      ring
    rw [e1, hg]; ring
  rw [div_eq_iff hTC, add_mul, key]
  field_simp
  ring

end


section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem weilDifferential_single_div_sub_eq_neg_sum {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (y : B.HPlace k L) (t f : L) (a : k)
    (ha : y.1.valuation (t - algebraMap k L a) < 1) : ∃ M : ℕ, ∀ c : k, c ≠ a → t ≠ algebraMap k L c →
    om (Pi.single y (f / (t - algebraMap k L c))) =
      -∑ j ∈ Finset.range M, om (Pi.single y (f * (t - algebraMap k L a) ^ j)) / (c - a) ^ (j + 1) := by
  obtain ⟨N, hN⟩ := exists_weilDifferential_single_mul_eq_zero hW y f
  refine ⟨N, fun c hca htc => ?_⟩
  set X := t - algebraMap k L a with hX
  have hb : c - a ≠ 0 := sub_ne_zero.2 hca
  have hB : algebraMap k L (c - a) ≠ 0 := (map_ne_zero _).2 hb
  have hXB : t - algebraMap k L c = X - algebraMap k L (c - a) := by
    rw [hX, map_sub]; ring
  have hXB0 : X - algebraMap k L (c - a) ≠ 0 := by
    rw [← hXB]; exact sub_ne_zero.2 htc
  rw [hXB, div_sub_eq_neg_geom_sum_add X _ f hB hXB0 N, Pi.single_add, map_add, hN _ ?_, add_zero, Pi.single_neg, map_neg,
    linearMap_single_finset_sum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, ← map_inv₀, linearMap_single_const_mul, div_eq_inv_mul]
  · intro u hu
    have hv1 : y.1.valuation (algebraMap k L (c - a)) = 1 := place_valuation_const_eq_one₉ y _ hb
    have hv2 : y.1.valuation (X - algebraMap k L (c - a)) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hv1]; exact ha), hv1]
    rw [map_div₀, map_mul, map_pow, map_pow, hv1, hv2, one_pow, one_mul, div_one]
    exact pow_le_pow_left₀ zero_le (hu.2 X ha) N

theorem weilDifferential_single_div_sub_eq_sum_at_pole {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (y : B.HPlace k L) (t f : L) (hy : t ∉ y.1) : ∃ M : ℕ, ∀ c : k,
    om (Pi.single y (f / (t - algebraMap k L c))) =
      ∑ j ∈ Finset.range M, c ^ j * om (Pi.single y (f * t⁻¹ ^ (j + 1))) := by
  obtain ⟨N, hN⟩ := exists_weilDifferential_single_mul_eq_zero hW y f
  refine ⟨N, fun c => ?_⟩
  have hv : 1 < y.1.valuation t := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hy
  have ht0 : t ≠ 0 := fun h => hy (h ▸ y.1.zero_mem)
  have hc1 : y.1.valuation (algebraMap k L c) ≤ 1 := (y.1.valuation_le_one_iff _).2 (y.2.1 c)
  have hvs : y.1.valuation (t - algebraMap k L c) = y.1.valuation t :=
    by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_right _ (lt_of_le_of_lt hc1 hv)
  have htc : t - algebraMap k L c ≠ 0 := by
    intro h; rw [h, map_zero] at hvs; rw [← hvs] at hv; exact absurd hv (not_lt.2 zero_le)
  have hti : y.1.valuation t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  rw [pole_id t _ f ht0 htc N, Pi.single_add, map_add, hN _ ?_, add_zero, linearMap_single_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, linearMap_single_const_mul]
  · intro u hu
    rw [map_div₀, map_mul, map_pow, map_pow, hvs]
    have h1 : y.1.valuation (algebraMap k L c) ^ N * y.1.valuation t⁻¹ ^ N ≤ y.1.valuation t⁻¹ ^ N :=
      mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hc1)
    rw [div_eq_mul_inv]
    refine le_trans (mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ hv.le)) (le_trans h1 ?_)
    exact pow_le_pow_left₀ zero_le (hu.2 _ hti) N

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
