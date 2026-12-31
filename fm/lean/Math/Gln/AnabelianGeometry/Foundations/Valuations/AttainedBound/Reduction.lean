import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DimensionInduction
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Forms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.GeneralForms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentForm
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.IndependentForms
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.LargestRoot

namespace PadicSections
namespace G

theorem GrdNineAChain_of (hF : IntegralLatticeCutOutByForms) (hL : LinearFormMonicEquationOverForms) : IntegralLatticeFree :=
  GrdNineAGlue_of_attain
    (GrdNineAForms_attain hF (formsLinearBoundAttained_of_reduce_of_independent GrdNineADrop_holds
      (independentFormsBoundAttained_of_monic_equation hL GrdNineARoot_holds)))

end G
end PadicSections
