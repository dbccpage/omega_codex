import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.PlaceBelow

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_valuation_aeval_div_sub_const_lt_one (x : B.HPlace ka K) {a : K} (hta : Transcendental ka a) {c : ka}
    (hac : x.1.valuation (a - algebraMap ka K c) < 1) (P Q : ka[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hle : Q.rootMultiplicity c ≤ P.rootMultiplicity c) :
    ∃ c' : ka, x.1.valuation (aeval a P / aeval a Q - algebraMap ka K c') < 1 := by
  obtain ⟨P1, hP1, hP1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP c
  obtain ⟨Q1, hQ1, hQ1d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ c
  have hP1c : P1.eval c ≠ 0 := fun h => hP1d (dvd_iff_isRoot.2 h)
  have hQ1c : Q1.eval c ≠ 0 := fun h => hQ1d (dvd_iff_isRoot.2 h)
  set i := P.rootMultiplicity c
  set j := Q.rootMultiplicity c
  set u := a - algebraMap ka K c with hudef
  have hu0 : u ≠ 0 := fun h => hta (by
    have : a = algebraMap ka K c := sub_eq_zero.1 h
    rw [this]; exact isAlgebraic_algebraMap c)
  have hPe : aeval a P = u ^ i * aeval a P1 := by
    conv_lhs => rw [hP1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hQe : aeval a Q = u ^ j * aeval a Q1 := by
    conv_lhs => rw [hQ1]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hvP1 := valuation_aeval_eq_one_of_eval_ne_zero₃ x hac P1 hP1c
  have hvQ1 := valuation_aeval_eq_one_of_eval_ne_zero₃ x hac Q1 hQ1c
  have hQ1a : aeval a Q1 ≠ 0 := fun h => by rw [h, map_zero] at hvQ1; exact zero_ne_one hvQ1
  obtain ⟨m, hm⟩ : ∃ m, i = j + m := ⟨i - j, by omega⟩
  have hy : aeval a P / aeval a Q = u ^ m * (aeval a P1 / aeval a Q1) := by
    rw [hPe, hQe, hm, pow_add]
    field_simp
  rw [hy]
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    refine ⟨P1.eval c / Q1.eval c, ?_⟩
    have hR : IsRoot (P1 - C (P1.eval c / Q1.eval c) * Q1) c := by
      simp only [IsRoot, eval_sub, eval_mul, eval_C]
      field_simp
      ring
    have hS := mul_divByMonic_eq_iff_isRoot.2 hR
    set S := (P1 - C (P1.eval c / Q1.eval c) * Q1) /ₘ (X - C c)
    have h1 : aeval a P1 - algebraMap ka K (P1.eval c / Q1.eval c) * aeval a Q1 = u * aeval a S := by
      have := congrArg (aeval a) hS
      rw [map_mul, map_sub, aeval_X, aeval_C, map_sub, map_mul, aeval_C] at this
      rw [this]
    have hSm : aeval a S ∈ x.1 := by
      apply aeval_mem_place_of_mem₃ x
      have h2 : u ∈ x.1 := (x.1.valuation_le_one_iff _).1 (le_of_lt hac)
      have := x.1.add_mem _ _ h2 (x.2.1 c)
      rwa [hudef, sub_add_cancel] at this
    have h3 : u ^ 0 * (aeval a P1 / aeval a Q1) - algebraMap ka K (P1.eval c / Q1.eval c) =
        u * aeval a S / aeval a Q1 := by
      rw [← h1, pow_zero, one_mul]
      field_simp
    rw [h3, map_div₀, map_mul, hvQ1, div_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((x.1.valuation_le_one_iff _).2 hSm)) hac
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, map_mul, map_div₀, hvP1, hvQ1, div_one, mul_one, map_pow]
    exact pow_lt_one₀ zero_le hac (by omega)

def ZerosDegreeEqFinrank : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (c : ka) (D : B.HDiv ka K), B.IsDivOf ka K (a - algebraMap ka K c) D →
    ∑ x ∈ D.support.filter (fun x => 0 < D x), D x * (x.deg : ℤ) =
      Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K

theorem rationalPlaceBelowZero_of_zerosDegreeEqFinrank (hd : ZerosDegreeEqFinrank) : RationalPlaceBelowZero := by
  intro ka K _ _ _ _ hK a hta c D hD x0 hx0
  obtain ⟨hu, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hac0 : x0.1.valuation (a - algebraMap ka K c) < 1 := by
    obtain ⟨t, ht⟩ := hu x0; rw [hD x0 t ht]; exact zpow_lt ht.1 hx0
  have hT : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K (adjoinGenSubConst a c) = a - algebraMap ka K c := by
    simp [adjoinGenSubConst]
  have hac : a - algebraMap ka K c ≠ 0 := fun h => hta (by
    have : a = algebraMap ka K c := sub_eq_zero.1 h
    rw [this]; exact isAlgebraic_algebraMap c)
  have hT0 : adjoinGenSubConst a c ≠ 0 := fun h => hac (by rw [← hT, h, map_zero])
  have hpos : ∀ x : B.HPlace ka K, 0 < D x ↔ x.1.valuation (a - algebraMap ka K c) < 1 := by
    intro x
    obtain ⟨t, ht⟩ := hu x
    rw [hD x t ht]
    refine ⟨zpow_lt ht.1, fun h => pos_of_zpow_lt_one_of_lt_one₂ ht.1 h ?_⟩
    rw [← hD x t ht]; exact (Valuation.ne_zero_iff _).2 hac
  refine ⟨UnramifiedCoverNorm.finiteDimensional_adjoin_simple_of_isAlgebraic ka K a hK.1 (AddLValEmbB.algOver hK a hta), ?_, ?_, ?_, ?_, ?_,
    hd ka K hK a hta c D hD⟩
  · rw [valuation_comap_algebraMap_lt_one_iff₂, hT]; exact hac0
  · intro y hy
    rw [valuation_comap_algebraMap_lt_one_iff₂] at hy
    rw [valuation_le_iff_div_mem₅ _ hT0, ValuationSubring.mem_comap, map_div₀, hT]
    exact rationalPlaceUniformizer_holds ka K hK a hta c x0 hac0 _ y.2 hy
  · intro x
    rw [hpos x]
    constructor
    · intro hx
      ext y
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 y.2
      change (y : K) ∈ x.1 ↔ (y : K) ∈ x0.1
      rw [hPQ]
      by_cases hP : P = 0
      · simp [hP]
      by_cases hQ : Q = 0
      · simp [hQ]
      rw [aeval_div_mem_iff_rootMultiplicity_le₂ x hta hx P Q hP hQ, aeval_div_mem_iff_rootMultiplicity_le₂ x0 hta hac0 P Q hP hQ]
    · intro heq
      have h1 : (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c) < 1 := by
        rw [valuation_comap_algebraMap_lt_one_iff₂, hT]; exact hac0
      rw [← heq, valuation_comap_algebraMap_lt_one_iff₂, hT] at h1
      exact h1
  · intro y hy
    rw [ValuationSubring.mem_comap] at hy
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 y.2
    change (y : K) ∈ x0.1 at hy
    by_cases hP : P = 0
    · refine ⟨0, ?_⟩
      rw [valuation_comap_algebraMap_lt_one_iff₂]
      have : (y : K) = 0 := by rw [hPQ, hP, map_zero, zero_div]
      simp [this]
    by_cases hQ : Q = 0
    · refine ⟨0, ?_⟩
      rw [valuation_comap_algebraMap_lt_one_iff₂]
      have : (y : K) = 0 := by rw [hPQ, hQ, map_zero, div_zero]
      simp [this]
    rw [hPQ, aeval_div_mem_iff_rootMultiplicity_le₂ x0 hta hac0 P Q hP hQ] at hy
    obtain ⟨c', hc'⟩ := exists_valuation_aeval_div_sub_const_lt_one x0 hta hac0 P Q hP hQ hy
    refine ⟨c', ?_⟩
    rw [valuation_comap_algebraMap_lt_one_iff₂]
    have : algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K (y - algebraMap ka _ c') =
        aeval a P / aeval a Q - algebraMap ka K c' := by
      rw [map_sub, ← hPQ]; rfl
    rw [this]; exact hc'
  · intro V hV hVt
    apply hT0
    have h1 : (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c) < 1 := by
      rw [valuation_comap_algebraMap_lt_one_iff₂, hT]; exact hac0
    rw [← hV, hVt, valuation_comap_algebraMap_lt_one_iff₂] at h1
    rw [valuation_lt_one_iff_inv_not_mem₁₀ _ ((_root_.map_ne_zero _).2 hT0)] at h1
    exact absurd (ValuationSubring.mem_top _) h1

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
