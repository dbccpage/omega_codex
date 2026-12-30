import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.StrangeCurve
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.TangentLinesMeet

namespace PadicSections.G.TrisecantLemmaMain

theorem tri_of : PadicSections.G.Mv.Tri :=
  PadicSections.G.TrisecantLemmaStatement.tri_of_parts PadicSections.G.TangentLinesMeet.genericTangentLinesMeet_holds PadicSections.G.StrangeCurve.tangentLinesConcurrent_holds

end PadicSections.G.TrisecantLemmaMain
