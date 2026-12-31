import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Forms.Radicial
import Gln.AnabelianGeometry.Foundations.Curves.Forms.LinearIndependence

namespace PadicSections.G.Mv

theorem curveForm_properties_of_hypothesis (hUpJ : UpJ) : FmG :=
  curveForm_properties_of_free_of_spanning freeOverSeparableClosure_holds (spanningAtRationalPoints_of_hypothesis hUpJ)

end PadicSections.G.Mv
