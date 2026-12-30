import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.CompatibilityFromParts
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Existence
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.FixedField

noncomputable section

namespace PadicSections.G.Compatibility₃

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobenius_twist_compatibility (hKp : PlaceDivisorFunctionFieldClause) (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) : TwistedCurveStatement :=
  PadicSections.G.CompatibilityFromParts.frobenius_twist_compatibility_of_parts (PadicSections.G.Existence₃.frobenius_twist_existence hKp hSp0 hJR hJ8 hJ8L)
    PadicSections.G.CurveMapFixed.fix_holds PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds

end PadicSections.G.Compatibility₃
