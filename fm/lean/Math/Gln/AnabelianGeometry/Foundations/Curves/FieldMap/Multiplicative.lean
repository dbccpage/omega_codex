import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.MultiplicativeBijection

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']
variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
  (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
  {P Q : HPlace k L} (hPQ : P ≠ Q)
include hF hF' exists_place_above₆ hprin hPQ

theorem normalizedPartner_isMul : IsMultiplicativeDivisorMap be (NormalizedPartner be P Q) (ValueRatioMap be P Q) := by
  have spec := fun {h : L} (h0 : h ≠ 0) => normalizedPartner_spec hF hF' exists_place_above₆ hprin hPQ h0
  refine ⟨⟨fun a b hab => ?_, fun g => ?_⟩, normalizedPartner_zero be P Q, normalizedPartner_one hF hF' exists_place_above₆ hprin hPQ,
    fun a b => ?_, fun h E h0 hE => ?_, fun V h c hv => ?_⟩
  · by_cases ha : a = 0
    · by_contra hb
      rw [ha, normalizedPartner_zero] at hab
      exact normalizedPartner_ne hF hF' exists_place_above₆ hprin hPQ (Ne.symm (by rintro rfl; exact hb ha)) hab.symm
    by_cases hb : b = 0
    · rw [hb, normalizedPartner_zero] at hab
      exact absurd hab (normalizedPartner_ne hF hF' exists_place_above₆ hprin hPQ ha)
    obtain ⟨Ea, ha1, ha2⟩ := (spec ha).1
    obtain ⟨Eb, hb1, hb2⟩ := (spec hb).1
    rw [hab] at ha2
    have hE := eq_of_divisorPushforward_eq be (fontaineMazurCompatibleSystem₂_div_uniq hF' ha2 hb2)
    rw [hE] at ha1
    obtain ⟨μ, hμ, rfl⟩ := exists_ne_zero_eq_const_mul_of_isDivOf hF ha1 hb1
    rw [normalizedPartner_const_mul hF hF' exists_place_above₆ hprin hPQ hb hμ] at hab
    have h1 : algebraMap k' L' (ValueRatioMap be P Q μ) = 1 :=
      mul_right_cancel₀ (normalizedPartner_ne hF hF' exists_place_above₆ hprin hPQ hb) (by rw [hab, one_mul])
    have h2 : ValueRatioMap be P Q μ = 1 := (algebraMap k' L').injective (by rw [h1, map_one])
    rw [eq_one_of_valueRatioMap_eq_one hF hF' exists_place_above₆ hprin hPQ h2, map_one, one_mul]
  · by_cases hg : g = 0
    · exact ⟨0, by rw [hg, normalizedPartner_zero]⟩
    obtain ⟨D', hD'⟩ := fontaineMazurCompatibleSystem₂_div hF' hg
    have hD : DivisorPushforward be.symm D' ∈ Prin k L :=
      (hprin _).2 (by rw [push_symm]; exact ⟨g, hg, hD'⟩)
    obtain ⟨h, h0, hh⟩ := hD
    have p : IsDivisorPartner be h g := ⟨_, hh, by rw [push_symm]; exact hD'⟩
    obtain ⟨ν, hν, hth⟩ := (spec h0).1.uniq hF hF' p
    obtain ⟨μ, rfl⟩ := valueRatioMap_surjective hF hF' exists_place_above₆ hprin hPQ ν
    have hμ : μ ≠ 0 := by
      rintro rfl; exact hν (valueRatioMap_zero hF hF' exists_place_above₆ hprin hPQ)
    refine ⟨algebraMap k L μ⁻¹ * h, ?_⟩
    rw [normalizedPartner_const_mul hF hF' exists_place_above₆ hprin hPQ h0 (inv_ne_zero hμ), hth, ← mul_assoc, ← map_mul,
      ← valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ, inv_mul_cancel₀ hμ, valueRatioMap_one hF hF' exists_place_above₆ hprin hPQ,
      map_one, one_mul]
  · by_cases ha : a = 0
    · rw [ha, zero_mul, normalizedPartner_zero, zero_mul]
    by_cases hb : b = 0
    · rw [hb, mul_zero, normalizedPartner_zero, mul_zero]
    exact normalizedPartner_mul hF hF' exists_place_above₆ hprin hPQ ha hb
  · obtain ⟨E', h1, h2⟩ := (spec h0).1
    rw [fontaineMazurCompatibleSystem₂_div_uniq hF hE h1]; exact h2
  · by_cases h0 : h = 0
    · subst h0
      have hc : c = 0 := by
        by_contra hc
        rw [zero_sub, Valuation.map_neg, PadicSections.K.PlaceFunctionValue.cval V hc] at hv
        exact lt_irrefl _ hv
      rw [hc, normalizedPartner_zero, valueRatioMap_zero hF hF' exists_place_above₆ hprin hPQ, map_zero, sub_zero, map_zero]
      exact zero_lt_one
    have hm := PadicSections.K.PlaceFunctionValue.mem hv
    have := (spec h0).2 V hm
    rwa [placeValue_eq hv] at this

end

theorem exists_isMultiplicativeDivisorMap (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] : ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be → FibrePropertyAll be →
      ∃ (th : L → L') (si : k → k'), IsMultiplicativeDivisorMap be th si := by
  intro be I exists_place_above₆
  haveI := I.closed
  haveI := I.closed'
  obtain ⟨P, -⟩ := fontaineMazurCompatibleSystem₂_avoid I.fun_field ∅
  obtain ⟨Q, hQ⟩ := fontaineMazurCompatibleSystem₂_avoid I.fun_field {P}
  have hPQ : P ≠ Q := fun e => hQ (by rw [e]; exact Finset.mem_singleton_self Q)
  exact ⟨NormalizedPartner be P Q, ValueRatioMap be P Q, normalizedPartner_isMul I.fun_field I.fun_field' exists_place_above₆ I.memPrincipalIff hPQ⟩

example (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
    [Algebra k' L'] (Lv : FieldMapInputs l k L k' L') : True := by
  have : FieldMapInputs l k L k' L' := { Lv with mul := exists_isMultiplicativeDivisorMap l k L k' L' }
  trivial

end G
end PadicSections
