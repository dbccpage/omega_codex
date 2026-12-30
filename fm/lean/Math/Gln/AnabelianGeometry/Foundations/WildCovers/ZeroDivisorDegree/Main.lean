import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PlacesAboveStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.PlaceBelowZero
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

namespace PadicSections
namespace Y
open PadicSections.B PadicSections.V

theorem zeros_total_degree_eq_finrank : ZeroDivisorDegreeEqFinrank := by
  intro K F _ _ _ _ hF x hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F := PadicSections.Y.Fin_fd hF hx
  have : CharZero (IntermediateField.adjoin K ({x} : Set F)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨Q0, hQ0⟩ := exists_zero_of_transcendental₂ hx
  set P := PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0 with hP
  let : Algebra P.1 F :=
    ((algebraMap (IntermediateField.adjoin K ({x} : Set F)) F).comp (algebraMap P.1 _)).toAlgebra
  have : IsScalarTower P.1 (IntermediateField.adjoin K ({x} : Set F)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := PadicSections.H.place_isDiscreteValuationRing₂ (isFunField_adjoin_transcendental₃ hF hx) P
  obtain ⟨s, o, h1, h2, h3⟩ :=
    exists_places_over_with_orders (F := F) P (isUnif_restrictPlace_generator hx0 Q0 hQ0) (fun a ha => restrictPlace_exists_const_residue hx0 Q0 hQ0 a ha)
  exact ⟨s, o, fun Q => (h1 Q).trans (restrictPlace_eq_iff_zero hx0 Q0 hQ0 Q), fun Q hQ => h2 Q hQ, h3⟩

end Y
end PadicSections
