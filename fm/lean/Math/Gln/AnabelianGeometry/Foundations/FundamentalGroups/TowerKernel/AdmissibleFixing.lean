import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.Stability
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants

def TowerFixedByAdmissible : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ t ∈ ProLTowerField p l X, ∃ U : Subgroup (HE.GK K), IsAdmissibleSubgroup p l X U ∧ ∀ h ∈ U, h t = t

def TowerFixerMemAdmissible : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ U : Subgroup (HE.GK K), IsAdmissibleSubgroup p l X U → ∀ g ∈ X.G, (∀ t ∈ ProLTowerField p l X, g t = t) → g ∈ U

theorem pKer_of (hA : TowerFixedByAdmissible) (hB : TowerFixerMemAdmissible) : TowerRestrictionKernel₃ := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS h g
  constructor
  · intro hg
    refine (mem_geometricProLKernelSet_iff p l).2 fun U hU => hB p l hpl ka K hK X hX hS U hU g.1 g.2 fun t ht => ?_
    have := congrArg (fun f : RingAut (ProLTowerField p l X) => ((f ⟨t, ht⟩ : ProLTowerField p l X) : HE.Cl K)) hg
    simpa [coe_towerRestriction_apply] using this
  · intro hg
    refine RingEquiv.ext fun t => Subtype.ext ?_
    obtain ⟨U, hU, hUt⟩ := hA p l hpl ka K hK X hX hS t t.2
    rw [coe_towerRestriction_apply]
    exact hUt g.1 ((mem_geometricProLKernelSet_iff p l).1 hg U hU)

end TowerKernelAdmissible
end G
end PadicSections
