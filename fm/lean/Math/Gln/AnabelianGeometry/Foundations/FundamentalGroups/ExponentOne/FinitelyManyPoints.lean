import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FiniteDegrees
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.ResidueDegreeFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.PointsOfPlaces
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.LocalStructure

noncomputable section

namespace PadicSections
namespace G

theorem finitePointsOverConstant_holds : FinitePointsOverConstant := by
  intro p _ c hc
  apply Set.Subsingleton.finite
  rintro w₁ ⟨W₁, rfl, h₁⟩ w₂ ⟨W₂, rfl, h₂⟩
  let a : ClosureConstantField₂ p := ⟨c, (mem_closureConstantField_iff_mem_kSet p c).2 hc⟩
  exact comap_kz_eq_of_liesAtProjectivePoint p W₁ W₂ (some a) h₁ h₂

theorem finitePointsOverInfinity_holds : FinitePointsOverInfinity := by
  intro p _
  apply Set.Subsingleton.finite
  rintro w₁ ⟨W₁, rfl, h₁⟩ w₂ ⟨W₂, rfl, h₂⟩
  exact comap_kz_eq_of_liesAtProjectivePoint p W₁ W₂ none h₁ h₂

theorem frobeniusFiniteDegreesAtConstants_of_fiberFinite (h4 : InertialPairFiberFinite) : FrobeniusFiniteDegreesAtConstants :=
  frobeniusFiniteDegreesAtConstants_of_finite_points inertialPairOfNontrivialImage_holds h4 finitePointsOverConstant_holds finitePointsOverInfinity_holds
    frobeniusOfResidueDegree_holds

end G
end PadicSections
