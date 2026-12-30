import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.FiniteGeneration

noncomputable section

namespace PadicSections.G.JacobianGenerationAssembly

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem generating_curves_of (hXt : PlaceDivisorEleventhStatement) (hRb : Rb) : JacobianPointsPassToProducts :=
  PadicSections.G.JacobianGeneratingPoints.generating_curves_of_parts (PadicSections.G.GenericPointNonconstant.jGf_of PadicSections.G.GenericPointFieldFiniteGeneration.genericPointFieldFG_of) (PadicSections.G.JacobianGenerationLemma.jGl_of hRb)
    (PadicSections.G.TrivialSpecialization₅.jGr_of hXt)

end PadicSections.G.JacobianGenerationAssembly
