import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.FrattiniSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.PairingDivisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.ConjugateKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.OrthogonalFilling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

namespace ProPGrothendieck.SO.U
theorem v4_of (H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (v1 : V1) (v2 : V2) (v3 : V3) (ie : VirtuallySolubleAction.RanksWithAlgebraicConstants) : V4 :=
  v4_join H.2.2.2.2.1 (v4a_of C.intersection_numbers_exist v1 v2) (v4b_of C.intersection_numbers_exist v3) (v4c_of C.intersection_numbers_exist) v4l_of (v4k_of C.intersection_numbers_exist) (v4d_holds k0) (v4e_holds ie v3) (v4f_holds k0 (v4b_of C.intersection_numbers_exist v3)) (v4g_of v3)
end ProPGrothendieck.SO.U
