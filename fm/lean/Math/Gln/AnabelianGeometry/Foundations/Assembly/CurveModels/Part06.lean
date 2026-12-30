import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.HassePolynomial.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_F_of
    (auxiliaryLemma_PG : PadicSections.G.LocalCurveModels.H.DegreeParallelogramLaw) :
    PadicSections.G.LocalCurveModels.H.HasseRootNoTorsionStatement ∧
    PadicSections.G.LocalCurveModels.E4 := by
  have auxiliaryLemma_Hs : PadicSections.G.LocalCurveModels.H.HasseRootNoTorsionStatement := PadicSections.G.LocalCurveModels.Hs_holds
  have hE4 : PadicSections.G.LocalCurveModels.E4 := PadicSections.G.LocalCurveModels.supersingularFrobenius_holds auxiliaryLemma_PG auxiliaryLemma_Hs
  exact ⟨auxiliaryLemma_Hs, hE4⟩
end PadicSections.G.LocalCurveModels
