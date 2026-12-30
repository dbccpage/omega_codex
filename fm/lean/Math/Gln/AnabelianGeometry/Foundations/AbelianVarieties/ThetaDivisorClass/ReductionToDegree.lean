import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.Assembly

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

theorem thetaPullback_class_of_degree (hdeg : ThetaPullbackDegreeClause) : Ktb := thetaPullback_class_of_finite_of_degree (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L) hdeg

end PadicSections.G.Mv
