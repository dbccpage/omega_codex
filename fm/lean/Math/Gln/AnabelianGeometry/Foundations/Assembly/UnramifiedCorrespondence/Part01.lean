import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.WhittakerProduct
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.PoincareSeries
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Approximation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Normalizer
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.Main02
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.MatrixIdentities
namespace PadicSections.G.FunctionFieldLanglands
open Cv in
theorem j6a_of (cc : Cv.LocalMatrixFunctionProperty) : J6a := fun kf kl =>
  ⟨w12_of kf kl, whittakerSumInvariance_of kf kl, w67_of kf, w8_of kf kl, finiteSpacesSmallRoots_of kf kl, godementJacquetCoefficient_of kf kl, whittakerUnfolding_of kf kl (whittakerSumInvariance_of kf kl) cc matrix_identities_hold⟩
end PadicSections.G.FunctionFieldLanglands
