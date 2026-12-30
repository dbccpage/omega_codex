import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.AbelianDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.ReductionCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.EqualResidues
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem residueAction_faithful_of_isFunField (hFun : ResidueCurveFunctionFieldGenus) :
    ResidueActionFaithful := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro σ hσ
  have hF := (hFun hTr hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW hS).1
  obtain ⟨x, hxt, -⟩ := hF.2.1
  have hRd := isNonconstantReductionOver_of_notMem_range O W hW x (by
    rintro ⟨y, rfl⟩
    exact hxt (isAlgebraic_algebraMap y))
  have hσI : σ ∈ grdOneI W := by
    refine ⟨fun y => hS σ y, fun y hy => ?_⟩
    have h : σ y ∈ W := (hS σ y).2 hy
    have e := hσ ⟨y, hy⟩
    have e2 : IsLocalRing.residue W ⟨y, hy⟩ = IsLocalRing.residue W ⟨σ y, h⟩ :=
      ((algebraMap (IsLocalRing.ResidueField W)
        (AlgebraicClosure (IsLocalRing.ResidueField W))).injective e).symm
    exact valuation_sub_lt_one_of_residue_eq W ⟨y, hy⟩ ⟨σ y, h⟩ e2
  have hH : σ ∈ grdOneH (⊥ : IntermediateField L (twT k₁ L A l (Set.range S))) := by
    unfold grdOneH
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _
  exact grdOne2K1_holds hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW
    (⊥ : IntermediateField L (twT k₁ L A l (Set.range S))) inferInstance hRd σ hH hσI

end G
end PadicSections
