import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PropertiesFromParts
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PlacesPullback
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Genus
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.FixedField

noncomputable section

namespace PadicSections.G.Properties₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobeniusTwistProperties_holds : TwP :=
  PadicSections.G.PowerInjectiveTwist.frobeniusTwistProperties_of_parts PadicSections.G.GenusUniqueness.gen_holds PadicSections.G.TwistPlaceBijection.bij_holds
    PadicSections.G.TwistPlaceBijection.frobeniusTwistPlacesPullback_holds PadicSections.G.CurveMapFixed.fix_holds

end PadicSections.G.Properties₂
