import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.FirstInclusion

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower

def InertiaLiftOverCompositum : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F →
  ∀ E : IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K), FiniteDimensional (CompositumWithConstants₂ p X.F) E → IsGalois (CompositumWithConstants₂ p X.F) E →
  ∀ W : ValuationSubring E, W ≠ ⊤ → ∀ τ ∈ galoisInertiaSet (CompositumWithConstants₂ p X.F) E W,
  ∃ (i : HE.GK K) (w : ValuationSubring (HE.Cl K)), w.comap (algebraMap E (HE.Cl K)) = W ∧
    HE.InertAt i w ∧ (∀ x : CompositumWithConstants₂ p X.F, i x = x) ∧ ∀ y : E, i (y : HE.Cl K) = ((τ y : E) : HE.Cl K)

end TowerKernelAdmissible
end G
end PadicSections
