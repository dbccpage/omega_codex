import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G

def ConditionalOpenImage : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → InertiaImageInertialAtConjugate → UnpairedPointSubsingleton → InertialPairFiberFinite → UnramifiedDegreeLeFiberCardAddOne →
    OpenImageInTameExtension

theorem openImageInTameExtension_of_conditionalOpenImage (h1a : InertialPairOfNontrivialImage) (h1b : InertialPairUniqueUpToInertia) (h1c : InertialPairEquivariant)
    (h1d : InertiaImageInertialAtConjugate) (h3 : UnpairedPointSubsingleton) (h4 : InertialPairFiberFinite) (h5 : UnramifiedDegreeLeFiberCardAddOne)
    (hO : ConditionalOpenImage) : OpenImageInTameExtension :=
  hO h1a h1b h1c h1d h3 h4 h5

end G
end PadicSections
