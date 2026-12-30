import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.OfFinite
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Main

namespace PadicSections.G.LocalCurveModels

theorem affinoid_algebra_properties (h1 : M1) (h2 : M2) (hL1 : L1) : ModelPatchingStatement :=
  PA_of_L1_Fm hL1 (finiteOverTateAlgebra_holds h1 h2 hL1)

end PadicSections.G.LocalCurveModels
