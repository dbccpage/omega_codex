import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.CompositeExtension

noncomputable section

namespace PadicSections
namespace G

theorem gaussRingAndPointExtension_holds : GaussRingAndPointExtension :=
  gaussRingAndPointExtension_of_subringExtends subringExtendsInsideExtension_holds

end G
end PadicSections
