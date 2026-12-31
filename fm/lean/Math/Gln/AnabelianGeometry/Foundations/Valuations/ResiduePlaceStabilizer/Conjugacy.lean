import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

open B

theorem residuePlaces_conjugate : ResidueTowerPlacesConjugate := by
  intro _ _ p l n g _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW hSt y y' _ _ hyy'
  let j := algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))
  have key : ∀ (c : L) (h : c ∈ towerRingComapBase W),
      baseResidueToAlgebraicClosure W (IsLocalRing.residue (towerRingComapBase W) ⟨c, h⟩) =
        j (IsLocalRing.residue W ⟨algebraMap L (twT k₁ L A l (Set.range S)) c, h⟩) := by
    intro c h
    unfold baseResidueToAlgebraicClosure grdOneLM grdOneResHom
    rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue]
    rfl
  have hz : ∀ z, baseResidueToAlgebraicClosure W z ∈ y ↔ baseResidueToAlgebraicClosure W z ∈ y' := fun z =>
    SetLike.ext_iff.1 hyy' z
  have hG : IsGalois L (twT k₁ L A l (Set.range S)) := tower_isGalois k₁ L A l _
  have hc : (CompositeValuationSubring₂.comp W j y).comap (algebraMap L (twT k₁ L A l (Set.range S))) =
      (CompositeValuationSubring₂.comp W j y').comap (algebraMap L (twT k₁ L A l (Set.range S))) := by
    ext c
    simp only [ValuationSubring.mem_comap, CompositeValuationSubring₂.mem_comp]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rw [← key c h] at h' ⊢
      exact (hz _).1 h'
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rw [← key c h] at h' ⊢
      exact (hz _).2 h'
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := L) _ _ hc
  refine ⟨ρ, fun a => ?_⟩
  have h1 := hρ a
  rw [CompositeValuationSubring₂.mem_comp, CompositeValuationSubring₂.mem_comp] at h1
  constructor
  · intro h
    obtain ⟨_, h'⟩ := h1.2 ⟨a.2, h⟩
    exact h'
  · intro h
    obtain ⟨_, h'⟩ := h1.1 ⟨(hSt ρ a).2 a.2, h⟩
    exact h'

end G
end PadicSections
