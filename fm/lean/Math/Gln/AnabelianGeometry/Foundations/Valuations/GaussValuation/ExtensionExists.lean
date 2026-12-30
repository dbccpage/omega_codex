import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionConstruction

noncomputable section

namespace PadicSections
namespace G

theorem GrdGaussEx_holds : ExistsRingOverGaussValuation := by
  intro k₁ L _ _ _ p O z h
  exact GrdGaussExCore_exists O z h.2.2.2.2.2.1

end G
end PadicSections
