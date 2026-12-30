import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.TensorFractionField
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PlaceBelow

noncomputable section

namespace PadicSections.G.ConstantFieldExtensionMain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem ex2_holds : CurveMapExistence :=
  PadicSections.G.ConstantFieldExtensionReduction.ex2_of PadicSections.G.FractionFieldExtension.ext_holds PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds

end PadicSections.G.ConstantFieldExtensionMain
