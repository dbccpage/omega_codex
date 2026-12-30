import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.Extension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

theorem thetaPullback_morphism_add : Ktd :=
  thetaPullback_sum_of_extension (ThetaMorphismSumExtensionProof.ext_of
    (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
    (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds JacobianConstruction.j8L)

end PadicSections.G.Mv
