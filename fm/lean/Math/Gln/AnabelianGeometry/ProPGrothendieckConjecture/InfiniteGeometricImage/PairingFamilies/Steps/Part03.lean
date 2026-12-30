import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.GoodPointExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.SeriesAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.AdditiveMapOnBasis

namespace ProPGrothendieck.SO.U
theorem x0_of (H : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (v4 : V4) : X0 :=
  have H' := And.intro H.1 (And.intro H.2.1 (And.intro H.2.2.1 (And.intro H.2.2.2.1 H.2.2.2.2.1)))
  X.x0_of H.2.2.1 (X.pairingAndRestriction_holds_of H') (X.existsExtensionSubgroup_of_pairingAndRestriction H' (X.pairingAndRestriction_holds_of H') k0 v4 VirtuallySolubleAction.triangular_cocycle_lemma_holds) (X.cocycleLineStatement_of_nodalFibres VirtuallySolubleAction.lineDenseInHull_holds)
end ProPGrothendieck.SO.U
