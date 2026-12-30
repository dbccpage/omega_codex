import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.KummerCoverUnit

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.H

theorem kummer_cover_unramified_off_of_base (hB : PadicSections.V.CurveBasicProperties.{0}) : KummerCoverUnramifiedOff := by
  intro k Fb Fb' _ _ _ _ _ _ _ hk hF hF' T l hl hlk g yb hy hadj hUl W V hVT hV t ht
  have : IsAlgClosed k := hk
  obtain ⟨hg0, D, hD, hDT⟩ := hUl
  have hFB := hB k Fb' hF'
  obtain ⟨t', ht'⟩ := hFB.2.1 W
  obtain ⟨h, hh⟩ := exists_valuation_div_pow_eq_one ht hD (hDT V hVT)
  rw [hV] at hh
  have ht0 : t ≠ 0 := uniformizer_ne_zero₇ ht
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne', div_zero, map_zero] at hh
    exact zero_ne_one hh
  have hu : W.1.valuation (algebraMap Fb Fb' (g / h ^ l)) = 1 := valuation_algebraMap_eq_one_of_comap₂ W.1 hh
  have hz : (yb / algebraMap Fb Fb' h) ^ l = algebraMap Fb Fb' (g / h ^ l) := by
    rw [div_pow, hy, map_div₀, map_pow]
  have halg : IsAlgebraic Fb yb := ⟨X ^ l - C g, X_pow_sub_C_ne_zero hl g, by simp [hy]⟩
  have hgen : ∀ x : Fb', ∃ q : Fb[X], x = aeval (yb / algebraMap Fb Fb' h) q := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin Fb {yb}).toSubalgebra := by
      rw [IntermediateField.mem_toSubalgebra, hadj]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    refine ⟨p.comp (C h * X), ?_⟩
    rw [aeval_comp]
    have : aeval (yb / algebraMap Fb Fb' h) (C h * X) = yb := by
      rw [map_mul, aeval_C, aeval_X]
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ yb ((_root_.map_ne_zero (algebraMap Fb Fb')).2 hh0)
    rw [this]
    exact hp.symm
  obtain ⟨α, hα⟩ := exists_base_valuation_eq_uniformizer W (hFB.2.2.2.2.2.1 W) hFB.2.2.1 hl hlk hz hu hgen ht'
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hα
    exact uniformizer_ne_zero₇ ht' ((Valuation.zero_iff _).1 hα.symm)
  have htV : (W.1.comap (algebraMap Fb Fb')).valuation t < 1 := hV ▸ ht.1
  have hαlt : (W.1.comap (algebraMap Fb Fb')).valuation α < 1 :=
    (comap_algebraMap_valuation_lt_one_iff₂ W.1 hα0).2 (hα ▸ ht'.1)
  have hαle : (W.1.comap (algebraMap Fb Fb')).valuation α ≤
      (W.1.comap (algebraMap Fb Fb')).valuation t := by
    have := ht.2 α (hV ▸ hαlt)
    rw [hV] at this
    exact this
  have heq : W.1.valuation (algebraMap Fb Fb' t) = W.1.valuation t' := by
    apply le_antisymm
    · exact ht'.2 _ ((comap_algebraMap_valuation_lt_one_iff₂ W.1 ht0).1 htV)
    · rw [← hα]
      exact (comap_algebraMap_valuation_le_iff₂ W.1 ht0).1 hαle
  refine ⟨heq ▸ ht'.1, fun a ha => heq ▸ ht'.2 a ha⟩

end G
end PadicSections
