import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.RamificationIndexOne
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.TransitivityOnPlaces
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

theorem exists_isUnif_of_isDiscreteValuationRing {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L)
    [IsDiscreteValuationRing V.1] : ∃ t : L, IsUnif V t := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V.1
  refine ⟨ϖ, ?_, fun a ha => ?_⟩
  · have : ϖ ∈ IsLocalRing.maximalIdeal V.1 := hϖ.not_isUnit
    exact (ValuationSubring.valuation_lt_one_iff V.1 ϖ).1 this
  · have haV : a ∈ V.1 := (V.1.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, haV⟩ : V.1) ∈ IsLocalRing.maximalIdeal V.1 :=
      (ValuationSubring.valuation_lt_one_iff V.1 ⟨a, haV⟩).2 ha
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨b, hb⟩ := hm
    have e : a = (ϖ : L) * (b : L) := congrArg Subtype.val hb
    rw [e, map_mul]
    have hb1 : V.1.valuation (b : L) ≤ 1 := (V.1.valuation_le_one_iff _).2 b.2
    calc V.1.valuation (ϖ : L) * V.1.valuation (b : L) ≤ V.1.valuation (ϖ : L) * 1 :=
          mul_le_mul_right hb1 _
      _ = V.1.valuation (ϖ : L) := mul_one _

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]

set_option linter.unusedSectionVars false

theorem inertia_trivial_iff_exists_uniformizer [IsAlgClosed k] (hF : IsFunField k L) (Q : HPlace k M) :
    galoisInertiaSet L M Q.1 = {1} ↔ ∃ t : L, IsUnif (LNormA_res (F' := L) Q) t ∧
      IsUnif Q (algebraMap L M t) := by
  set V := LNormA_res (F' := L) Q with hV
  letI : IsDiscreteValuationRing V.1 := place_isDiscreteValuationRing₂ hF V
  letI : Algebra V.1 M := ((algebraMap L M).comp (algebraMap V.1 L)).toAlgebra
  haveI : IsScalarTower V.1 L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : PerfectField (IsLocalRing.maximalIdeal V.1).ResidueField :=
    perfectField_residueField_of_constants V fun a ha => exists_const_valuation_sub_lt_one₃ (trdeg_le_one_of_isFunField hF) V ha
  have hQ : LNormA_res (F' := L) Q = V := rfl
  letI := galoisActionIntegralClosure V (M := M)
  have hc := card_inertia_eq_ramificationIdx_place V Q hQ
  obtain ⟨t, ht⟩ := exists_isUnif_of_isDiscreteValuationRing V
  have key : galoisInertiaSet L M Q.1 = {1} ↔ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.ramificationIdx V.1 = 1 := by
    rw [← hc, Subgroup.card_eq_one]
    constructor
    · intro h
      ext σ
      simp only [Subgroup.mem_bot]
      rw [← integralClosure_inertia_of_place_over V Q hQ, h, Set.mem_singleton_iff]
    · intro h
      ext σ
      rw [Set.mem_singleton_iff, integralClosure_inertia_of_place_over V Q hQ, h, Subgroup.mem_bot]
  rw [key]
  constructor
  · intro h
    exact ⟨t, ht, (isUnif_iff_ramificationIdx_eq_one V Q hQ ht).2 h⟩
  · rintro ⟨t', ht', hu⟩
    exact (isUnif_iff_ramificationIdx_eq_one V Q hQ ht').1 hu

theorem inertia_trivial_iff_forall_uniformizer [IsAlgClosed k] (hF : IsFunField k L) (Q : HPlace k M) :
    galoisInertiaSet L M Q.1 = {1} ↔ ∀ t : L, IsUnif (LNormA_res (F' := L) Q) t →
      IsUnif Q (algebraMap L M t) := by
  set V := LNormA_res (F' := L) Q with hV
  letI : IsDiscreteValuationRing V.1 := place_isDiscreteValuationRing₂ hF V
  rw [inertia_trivial_iff_exists_uniformizer hF Q]
  constructor
  · rintro ⟨t, ht, hu⟩ t' ht'
    letI : Algebra V.1 M := ((algebraMap L M).comp (algebraMap V.1 L)).toAlgebra
    haveI : IsScalarTower V.1 L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hQ : LNormA_res (F' := L) Q = V := rfl
    exact (isUnif_iff_ramificationIdx_eq_one V Q hQ ht').2 ((isUnif_iff_ramificationIdx_eq_one V Q hQ ht).1 hu)
  · intro h
    obtain ⟨t, ht⟩ := exists_isUnif_of_isDiscreteValuationRing V
    exact ⟨t, ht, h t ht⟩

theorem galois_transitive_on_places_of_isFunField (hF : IsFunField k L) (Q Q' : HPlace k M)
    (h : LNormA_res (F' := L) Q = LNormA_res (F' := L) Q') :
    ∃ σ : M ≃ₐ[L] M, ∀ a, a ∈ Q'.1 ↔ σ.symm a ∈ Q.1 := by
  set V := LNormA_res (F' := L) Q with hV
  letI : IsDiscreteValuationRing V.1 := place_isDiscreteValuationRing₂ hF V
  letI : Algebra V.1 M := ((algebraMap L M).comp (algebraMap V.1 L)).toAlgebra
  haveI : IsScalarTower V.1 L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact galois_transitive_on_places_above_discrete V Q Q' rfl h.symm

end

end G
end PadicSections
