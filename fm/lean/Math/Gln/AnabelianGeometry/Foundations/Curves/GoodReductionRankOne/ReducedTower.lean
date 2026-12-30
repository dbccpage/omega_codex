import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2Tail_of (hT : ReducedTowerOfStableRing) : StableValuationHasReducedTower := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  obtain ⟨Sb, hCb, hmem, be, heq, hcusp⟩ := hT hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  refine ⟨IsLocalRing.ResidueField (towerRingComapBase W), AlgebraicClosure (IsLocalRing.ResidueField W),
    inferInstance, inferInstance, (constantResidueToBaseResidue hW).toAlgebra, (baseResidueToAlgebraicClosure W).toAlgebra, Sb, hCb, ?_⟩
  let r : W →+* twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) :=
    ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)).codRestrict _ (fun a => (hmem _).2 ⟨a, rfl⟩)
  have hr : ∀ a : W, ((r a : twT _ _ _ l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) =
      grdOneRed W a := fun _ => rfl
  refine ⟨r, ?_, ?_, ?_, ?_, ?_, be, ?_, hcusp⟩
  · intro z
    obtain ⟨a, ha⟩ := (hmem z).1 z.2
    exact ⟨a, Subtype.ext ((hr a).trans ha)⟩
  · intro a
    rw [← ZeroMemClass.coe_eq_zero, hr, grdOneRed, map_eq_zero_iff _ (RingHom.injective _),
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · intro c hc h
    apply Subtype.ext
    rfl
  · intro x h
    exact ⟨IsLocalRing.residue _ ⟨x, h⟩, Subtype.ext rfl⟩
  · intro y
    obtain ⟨x0, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨x0.1, x0.2, Subtype.ext rfl⟩
  · intro σ a h
    apply Subtype.ext
    exact (heq σ a h ((hmem _).2 ⟨a, rfl⟩)).symm

end G
end PadicSections
