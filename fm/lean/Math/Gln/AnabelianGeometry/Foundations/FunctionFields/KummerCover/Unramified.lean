import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UnramifiedStatement
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace H

open Polynomial PadicSections.B

theorem kummerCoverUnramifiedAlgClosed_of (hB : PadicSections.V.CurveBasicProperties.{0}) : KummerCoverUnramifiedAlgClosed := by
  intro k F F' _ _ _ _ _ _ _ _ hF hF' n f y hn hnk hy hadj _ hdiv P'
  have hne := kummer_place_comap_ne_top P' hn hy hadj
  refine ⟨PlaceTrace P' hne, rfl, ?_⟩
  intro t t' ht ht'
  rw [pow_one]
  have ht0 : t ≠ 0 := uniformizer_ne_zero₇ ht
  apply le_antisymm
  · exact ht'.2 _ ((comap_algebraMap_valuation_lt_one_iff₂ P'.1 ht0).1 ht.1)
  · obtain ⟨h, hh⟩ := hdiv (PlaceTrace P' hne)
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne', div_zero, map_zero] at hh
      exact zero_ne_one hh
    have hu : P'.1.valuation (algebraMap F F' (f / h ^ n)) = 1 := valuation_algebraMap_eq_one_of_comap₂ P'.1 hh
    have hιh : algebraMap F F' h ≠ 0 := (_root_.map_ne_zero _).2 hh0
    have hz : (y / algebraMap F F' h) ^ n = algebraMap F F' (f / h ^ n) := by
      rw [div_pow, hy, map_div₀, map_pow]
    have halg : IsAlgebraic F y := ⟨X ^ n - C f, X_pow_sub_C_ne_zero hn f, by simp [hy]⟩
    have hgen : ∀ x : F', ∃ q : F[X], x = aeval (y / algebraMap F F' h) q := by
      intro x
      have hx : x ∈ (IntermediateField.adjoin F {y}).toSubalgebra := by
        rw [IntermediateField.mem_toSubalgebra, hadj]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
        Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨p, hp⟩ := hx
      refine ⟨p.comp (C h * X), ?_⟩
      rw [aeval_comp]
      have : aeval (y / algebraMap F F' h) (C h * X) = y := by
        rw [map_mul, aeval_C, aeval_X]
        field_simp
      rw [this]
      exact hp.symm
    have hFB := hB k F' hF'
    obtain ⟨α, hα⟩ := exists_base_valuation_eq_uniformizer P' (hFB.2.2.2.2.2.1 P') hFB.2.2.1 hn hnk hz hu hgen ht'
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hα
      exact uniformizer_ne_zero₇ ht' ((Valuation.zero_iff _).1 hα.symm)
    have hαlt : (PlaceTrace P' hne).1.valuation α < 1 :=
      (comap_algebraMap_valuation_lt_one_iff₂ P'.1 hα0).2 (hα ▸ ht'.1)
    rw [← hα]
    exact (comap_algebraMap_valuation_le_iff₂ P'.1 ht0).1 (ht.2 α hαlt)

end H
end PadicSections
