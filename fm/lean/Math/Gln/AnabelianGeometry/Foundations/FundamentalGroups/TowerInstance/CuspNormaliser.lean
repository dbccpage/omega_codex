import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus

namespace PadicSections
namespace G
namespace HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def cuspSubgroupSelfNormalizing (T : VcTowG p l n K E0 π c0 S PL C Gp) : Prop :=
  ∀ r (i : Fin (n + r)) (f : (T.pr r).ker),
    (fun z => (f : T.E (r + 1)) * z * (f : T.E (r + 1))⁻¹) ''
        (closedCyclicSubgroup (fun j => ((T.c r j : (T.pr r).ker) : T.E (r + 1))) i : Set (T.E (r + 1))) =
      (closedCyclicSubgroup (fun j => ((T.c r j : (T.pr r).ker) : T.E (r + 1))) i : Set (T.E (r + 1))) →
    (f : T.E (r + 1)) ∈ closedCyclicSubgroup (fun j => ((T.c r j : (T.pr r).ker) : T.E (r + 1))) i

end HR
end G
end PadicSections
