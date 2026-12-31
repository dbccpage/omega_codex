import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

namespace PadicSections
namespace V

open B

def FunctionDivisorExists : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK →
    ∀ f : FK, f ≠ 0 → ∃ D : HDiv K FK, IsDivOf K FK f D

theorem uniformizersAndDivisorsExist_of_divisorExists (h : FunctionDivisorExists) : UniformizersAndDivisorsExist :=
  fun K FK _ _ _ hF => ⟨Sec4RUnifB_unif.{0} K FK hF, h K FK hF⟩

theorem degreeOnePlacesInjectPic_of_divisorExists (hD : FunctionDivisorExists) (hR : PlaceResidueFieldFiniteDim) : DegreeOnePlacesInjectPic :=
  degreeOnePlacesInjectPic_of_dimAddEffectiveLe (uniformizersAndDivisorsExist_of_divisorExists hD) (riemannRochDimAddEffectiveLe_of_residueFinite (uniformizersAndDivisorsExist_of_divisorExists hD) hR)

end V
end PadicSections
