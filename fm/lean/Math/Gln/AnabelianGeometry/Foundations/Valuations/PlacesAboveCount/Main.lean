import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Count
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ResidueConstant

noncomputable section

namespace PadicSections
namespace G

theorem residueIsConstant_holds : ResidueIsConstant := by
  intro p _ W hw a ha
  have hW : W ≠ ⊤ := by
    rintro rfl
    apply hw
    ext x
    simp
  rcases W.valuation_lt_one_or_eq_one ⟨a, ha⟩ with h | h
  · refine ⟨0, ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩, ?_⟩
    simpa using h
  · exact unit_residue_eq_constant_holds p W hW a h

theorem unramified_degree_bound_holds : UnramifiedDegreeLeFiberCardAddOne :=
  unramifiedDegreeLeFiberCard_of_degreeLeCardPoints valuationSubringsConjugate_holds (degreeLeCardPoints_of_conjugate_of_inertia valuationSubringsConjugate_holds (geometricDecompositionIsInertia_of_residueIsConstant residueIsConstant_holds))
    inertiaFixesConstants_holds

end G
end PadicSections
