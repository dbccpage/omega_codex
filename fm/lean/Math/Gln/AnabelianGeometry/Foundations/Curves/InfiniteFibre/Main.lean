import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.FirstProjection

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem infiniteFibreProperty_holds : InfiniteFibreProperty := infiniteFibreProperty_of_infiniteProjectionCase infiniteProjectionCase_holds

end PadicSections.G.Mv
