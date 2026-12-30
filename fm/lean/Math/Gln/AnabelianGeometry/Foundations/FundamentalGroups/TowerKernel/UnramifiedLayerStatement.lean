import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower

def AdmissibleLayerUnramified : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ U : Subgroup (HE.GK K), IsAdmissibleSubgroup p l X U →
  ∀ E : IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K), FiniteDimensional (CompositumWithConstants₂ p X.F) E → IsGalois (CompositumWithConstants₂ p X.F) E →
    (∀ u ∈ U, (∀ c ∈ HE.kSet (K := K) p, u c = c) → ∀ y ∈ E, u y = y) →
    twUnramOff (kF (K := K) p) (CompositumWithConstants₂ p X.F) (HE.Cl K) (PlacesOverExcludedSet p X) E

end TowerKernelAdmissible
end G
end PadicSections
