import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.FixingDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.ReductionDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.EqualResidues
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem residues_fixed_only_by_one_of_reduction (hR : BottomLayerIsReduction) : ReducedTowerFixerOfReductionsTrivial := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin ρ hρc hρs hcomp π hπ hinj τ hτ
  have hRd := hR hTr hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW hS Sb hCb
  have hσI : ρ τ ∈ grdOneI W := by
    refine ⟨fun y => hS (ρ τ) y, fun y hy => ?_⟩
    have h : ρ τ y ∈ W := (hS (ρ τ) y).2 hy
    have e := hcomp τ ⟨y, hy⟩ h
    rw [hτ ⟨y, hy⟩] at e
    have e2 : IsLocalRing.residue W ⟨y, hy⟩ = IsLocalRing.residue W ⟨ρ τ y, h⟩ :=
      (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).injective e
    exact valuation_sub_lt_one_of_residue_eq W ⟨y, hy⟩ ⟨ρ τ y, h⟩ e2
  have hH : ρ τ ∈ grdOneH (⊥ : IntermediateField L (twT k₁ L A l (Set.range S))) := by
    unfold grdOneH
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _
  have h1 := grdOne2K1_holds hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW (⊥ : IntermediateField L (twT k₁ L A l (Set.range S)))
    inferInstance hRd (ρ τ) hH hσI
  exact hinj (by rw [h1, map_one])

end G
end PadicSections
