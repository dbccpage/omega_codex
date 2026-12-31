import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.AffineCentre
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanPlaceResidue

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuation_pow_sub_pow_lt_one₁₄ (V : ValuationSubring Y) {x w : Y} (hx : x ∈ V) (hw : w ∈ V)
    (h : V.valuation (x - w) < 1) (N : ℕ) : V.valuation (x ^ N - w ^ N) < 1 := by
  obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow (⟨x, hx⟩ : V) ⟨w, hw⟩ N
  have e2 := congrArg Subtype.val he
  push_cast at e2
  rw [e2, map_mul]
  exact mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 e.2)

theorem valuation_inv_sub_inv_lt_one (V : B.HPlace k Y) {z : Y} {a : k} (ha : a ≠ 0) (hz0 : z ≠ 0) (hzi : z⁻¹ ∈ V.1)
    (h : V.1.valuation (z - algebraMap k Y a) < 1) :
    V.1.valuation (z⁻¹ - algebraMap k Y a⁻¹) < 1 := by
  have e : z⁻¹ - algebraMap k Y a⁻¹ = -(z - algebraMap k Y a) * z⁻¹ * algebraMap k Y a⁻¹ := by
    have : algebraMap k Y a ≠ 0 := by simpa using ha
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg]
  exact mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le h ((V.1.valuation_le_one_iff _).2 hzi))
    ((V.1.valuation_le_one_iff _).2 (V.2.1 _))

theorem integ (N : ℕ) (c : k) (z y : Y)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (Q : k[X][X]) :
    IsIntegral (IntermediateField.adjoin k ({z} : Set Y)) (BivariateAeval z y Q) := by
  set F0 := IntermediateField.adjoin k ({z} : Set Y)
  have hzF : z ∈ F0 := IntermediateField.mem_adjoin_simple_self k z
  have hgF : z ^ N + (algebraMap k Y c / z) ^ N ∈ F0 :=
    add_mem (pow_mem hzF _) (pow_mem (div_mem (IntermediateField.algebraMap_mem _ c) hzF) _)
  have hz : IsIntegral F0 z := by
    have : (algebraMap F0 Y ⟨z, hzF⟩) = z := rfl
    rw [← this]; exact isIntegral_algebraMap
  have hy : IsIntegral F0 y := by
    refine ⟨X ^ 2 + (X - C ⟨_, hgF⟩), ?_, ?_⟩
    · apply monic_X_pow_add
      rw [degree_X_sub_C]; norm_num
    · simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      rw [← add_sub_assoc, hrel]
      exact sub_self _
  have hmem : BivariateAeval z y Q ∈ Algebra.adjoin k ({z, y} : Set Y) :=
    (mem_adjoin_pair_iff_exists_bivariateAeval z y _).mpr ⟨Q, rfl⟩
  have hle : Algebra.adjoin k ({z, y} : Set Y) ≤ (integralClosure F0 Y).restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    intro t ht
    rcases ht with h | h
    · rw [h]; exact hz
    · rw [Set.mem_singleton_iff.mp h]; exact hy
  exact hle hmem

theorem main [IsAlgClosed k] (N : ℕ) (c : k) (z y : Y) (hz0 : z ≠ 0)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y))
    (V : B.HPlace k Y) (hzV : z ∈ V.1) (hziV : z⁻¹ ∈ V.1) :
    ∃ a b : k, a ≠ 0 ∧ b ^ 2 + b = a ^ N + (c / a) ^ N ∧
      V.1.valuation (z - algebraMap k Y a) < 1 ∧ V.1.valuation (y - algebraMap k Y b) < 1 := by
  have hcz : algebraMap k Y c / z ∈ V.1 := by
    rw [div_eq_mul_inv]; exact V.1.mul_mem _ _ (V.2.1 c) hziV
  have hgV : z ^ N + (algebraMap k Y c / z) ^ N ∈ V.1 :=
    V.1.add_mem _ _ (V.1.pow_mem hzV _) (V.1.pow_mem hcz _)
  have hyV : y ∈ V.1 := by
    refine mem_valuationSubring_of_monic_relation V.1 y 2
      (fun i => if i = 0 then -(z ^ N + (algebraMap k Y c / z) ^ N) else 1) ?_ ?_
    · intro i; split_ifs
      · exact V.1.neg_mem _ hgV
      · exact V.1.one_mem
    · simp [Finset.sum_range_succ]
      linear_combination hrel
  set F0 := IntermediateField.adjoin k ({z} : Set Y)
  obtain ⟨a, ha⟩ : ∃ a : k, V.1.valuation (z - algebraMap k Y a) < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h1 : ∀ a : k, V.1.valuation (z - algebraMap k Y a) = 1 := fun a =>
      le_antisymm (place_valuation_le_one_of_mem V _ (V.1.sub_mem hzV (V.2.1 a))) (hno a)
    have hF : ∀ t : F0, (t : Y) ∈ V.1 := by
      intro t
      obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (t : Y)).mp t.2
      rw [hrs]
      by_cases hs : s = 0
      · simp [hs]
      · rw [← V.1.valuation_le_one_iff, map_div₀, valuation_aeval_eq_one_of_sub_const V z h1 s hs, div_one]
        exact place_valuation_le_one_of_mem V _ (aeval_mem_place₄ V z hzV r)
    apply V.2.2
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨α, β, -, rfl⟩ := exists_eq_bivariateAeval_div z y hgen x
    rw [div_eq_mul_inv]
    exact V.1.mul_mem _ _ (mem_valuationSubring_of_isIntegral_intermediateField F0 V.1 hF _ (integ N c z y hrel α))
      (mem_valuationSubring_of_isIntegral_intermediateField F0 V.1 hF _ (integ N c z y hrel β).inv)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at ha
    have h1 : V.1.valuation z * V.1.valuation z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
    have := mul_lt_one_of_lt_of_le ha (place_valuation_le_one_of_mem V _ hziV)
    rw [h1] at this
    exact lt_irrefl _ this
  set g := a ^ N + (c / a) ^ N with hgdef
  set h : k[X] := X ^ 2 + (X - C g) with hh
  have hmon : h.Monic := by
    rw [hh]; apply monic_X_pow_add
    rw [degree_X_sub_C]; norm_num
  have hroots := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := h))
  rw [hmon.leadingCoeff, C_1, one_mul] at hroots
  have hlt : V.1.valuation (aeval y h) < 1 := by
    have e : aeval y h = (z ^ N - algebraMap k Y a ^ N) +
        ((algebraMap k Y c / z) ^ N - (algebraMap k Y (c / a)) ^ N) := by
      rw [hh]; simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, hgdef]
      rw [← add_sub_assoc, hrel]; ring
    have hc1 : V.1.valuation (algebraMap k Y c / z - algebraMap k Y (c / a)) < 1 := by
      have e2 : algebraMap k Y c / z - algebraMap k Y (c / a) =
          algebraMap k Y c * (z⁻¹ - algebraMap k Y a⁻¹) := by
        rw [div_eq_mul_inv c, map_mul]; ring
      rw [e2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))
        (valuation_inv_sub_inv_lt_one V ha0 hz0 hziV ha)
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (valuation_pow_sub_pow_lt_one₁₄ V.1 hzV (V.2.1 a) ha N) (valuation_pow_sub_pow_lt_one₁₄ V.1 hcz (V.2.1 (c / a)) hc1 N))
  rw [← hroots, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at hlt
  obtain ⟨b, hb, hbv⟩ : ∃ b ∈ h.roots, V.1.valuation (y - algebraMap k Y b) < 1 := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    apply absurd hlt
    rw [not_lt, Multiset.prod_eq_one]
    intro x hx
    simp only [Multiset.mem_map, Function.comp] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [map_sub, aeval_X, aeval_C]
    exact le_antisymm (place_valuation_le_one_of_mem V _ (V.1.sub_mem hyV (V.2.1 b))) (hno b hb)
  refine ⟨a, b, ha0, ?_, ha, hbv⟩
  have hr := (mem_roots hmon.ne_zero).mp hb
  simp only [hh, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hr
  linear_combination hr

end

end KloostermanPlaceResidue
end G
end PadicSections
