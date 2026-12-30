import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosAndSubfield

namespace PadicSections
namespace Y
open PadicSections.B Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem adjoin_simple_generator_eq_top (x : F) :
    IntermediateField.adjoin K ({(⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ :
      IntermediateField.adjoin K ({x} : Set F))} : Set (IntermediateField.adjoin K ({x} : Set F))) = ⊤ := by
  set L := IntermediateField.adjoin K ({x} : Set F)
  set y : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  refine eq_top_iff.2 fun a _ => ?_
  have hm : (a : F) ∈ (IntermediateField.adjoin K ({y} : Set L)).map L.val := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact a.2
  obtain ⟨b, hb, hba⟩ := (IntermediateField.mem_map _).1 hm
  have : b = a := Subtype.ext hba
  rw [← this]; exact hb

theorem isFunField_adjoin_transcendental₃ (hF : IsFunField K F) {x : F} (hx : Transcendental K x) :
    IsFunField K (IntermediateField.adjoin K ({x} : Set F)) := by
  set L := IntermediateField.adjoin K ({x} : Set F)
  set y : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have htop : IntermediateField.adjoin K ({y} : Set L) = ⊤ := adjoin_simple_generator_eq_top x
  refine ⟨⟨{y}, by rw [Finset.coe_singleton]; exact htop⟩, ⟨y, ?_, ⟨fun a => ?_⟩⟩, fun a ha => ?_⟩
  · exact (transcendental_algebraMap_iff (algebraMap L F).injective).1 hx
  · have h : a ∈ IntermediateField.adjoin K ({y} : Set L) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (A := L) (⟨a, h⟩ : IntermediateField.adjoin K ({y} : Set L))
  · obtain ⟨c, hc⟩ := hF.2.2 (algebraMap L F a) (ha.algebraMap)
    exact ⟨c, Subtype.ext hc⟩

theorem valuation_isEquiv_comap_of_eq_comap {L : Type} [Field L] [Algebra L F] (A : ValuationSubring L) (B : ValuationSubring F)
    (h : A = B.comap (algebraMap L F)) : A.valuation.IsEquiv (B.valuation.comap (algebraMap L F)) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation, h]
  ext a
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

end
end Y
end PadicSections
