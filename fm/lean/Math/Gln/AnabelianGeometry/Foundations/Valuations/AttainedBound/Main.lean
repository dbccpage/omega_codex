import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsExistence
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyPolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FiniteOverForms
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists

noncomputable section

namespace PadicSections
namespace G

theorem GrdNineA_holds : IntegralLatticeFree :=
  GrdNineAChain_of (GrdNineAForms_of GrdGaussEx_holds GrdNineAFormsChar_holds GrdNineAPol_coord)
    GrdNineAInt_lift

end G
end PadicSections
