import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G

open HR

def vcTowGSt : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → l.Prime → p ≠ l → 1 ≤ n → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
      ∃ T : VcTowG p l n K E π c S PL C (Gla 1 1), VcTowOutG T

end G
end PadicSections

end
