import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.InverseCoordinate
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem integralModelBasis_of_criterion_of_basis (hA : ChartIntegralityCriterion) (hB : ChartIntegralBasisExists) : M1 := by
  intro l _ Ω κ F _ _ _ _ b M u hu
  rcases hu with rfl | rfl
  · exact ⟨hA l Ω κ F b M, fun i a ha => LtL_holds M i a ha, hB l Ω κ F b M⟩
  · exact ⟨hA l Ω κ F b (InverseGaussModel M), fun i a ha => LtL_holds M i a ha,
      hB l Ω κ F b (InverseGaussModel M)⟩

end PadicSections.G.LocalCurveModels
