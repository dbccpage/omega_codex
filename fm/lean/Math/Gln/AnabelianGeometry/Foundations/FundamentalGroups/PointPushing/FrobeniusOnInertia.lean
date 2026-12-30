import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericInertia
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem baseChangeCurveIsFunctionField_holds : BaseChangeCurveIsFunctionField := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hB
  have : IsAlgClosed A := hB.2.2.1
  obtain ⟨_, _, h, -⟩ := constantExtension_isFunField_finrank_eq (k := k) (Om := A) (L := L) (F := F) hB.2.2.2.2.1
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2 hB.2.1
  exact h

theorem frobenius_on_generic_inertia_of_conj_of_generator (hAd : GaloisConjHomeomorphism) (hFC : FrobeniusOnCanonicalGenerator) :
    FrobeniusActionOnInertia :=
  frobenius_on_generic_inertia_of_function_field hAd hFC baseChangeCurveIsFunctionField_holds

end G
end PadicSections
