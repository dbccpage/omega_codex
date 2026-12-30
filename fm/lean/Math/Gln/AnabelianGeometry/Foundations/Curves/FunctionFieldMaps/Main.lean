import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.ReductionCompatibility

noncomputable section

namespace PadicSections.G.CurveMapOnPlacesProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mp0_holds (hJ8 : J8) (hJR : CurveWithFormFifthStatement) : FunctionFieldMapProperties :=
  PadicSections.G.CurveMapOnPlaces.mp0_of PadicSections.G.CurveMapFinite.fin_holds PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds
    PadicSections.G.CurveMapFixed.fix_holds (PadicSections.G.CurveMapReduction.red_of hJ8) hJR

end PadicSections.G.CurveMapOnPlacesProof
