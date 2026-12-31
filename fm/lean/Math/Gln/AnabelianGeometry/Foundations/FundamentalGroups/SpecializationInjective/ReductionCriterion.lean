import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

theorem isNonconstantReductionOver_of_notMem_range {k₁ L T : Type} [Field k₁] [Field L] [Field T] [Algebra k₁ L]
    [Algebra L T] (O : ValuationSubring k₁) (W : ValuationSubring T)
    (hW : ∀ c : k₁, algebraMap L T (algebraMap k₁ L c) ∈ W ↔ c ∈ O)
    (x : IsLocalRing.ResidueField (W.comap (algebraMap L T)))
    (hx : x ∉ Set.range (grdOneResHom (algebraMap k₁ L) O (W.comap (algebraMap L T))
      (fun c => hW c))) :
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) (⊥ : IntermediateField L T)) O
      (W.comap (⊥ : IntermediateField L T).val.toRingHom) := by
  have hov : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (⊥ : IntermediateField L T)) O
      (W.comap (⊥ : IntermediateField L T).val.toRingHom) := fun c => hW c
  refine ⟨hov, fun hs => hx ?_⟩
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
  let b' : W.comap (⊥ : IntermediateField L T).val.toRingHom :=
    ⟨algebraMap L (⊥ : IntermediateField L T) b, b.2⟩
  obtain ⟨c, hc⟩ := hs (IsLocalRing.residue _ b')
  obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
  refine ⟨IsLocalRing.residue O c0, ?_⟩
  let ψ := grdOneResHom (⊥ : IntermediateField L T).val.toRingHom
    (W.comap (⊥ : IntermediateField L T).val.toRingHom) W (fun _ => Iff.rfl)
  let χ := grdOneResHom (algebraMap L T) (W.comap (algebraMap L T)) W (fun _ => Iff.rfl)
  apply χ.injective
  have h2 := congrArg ψ hc
  simp only [ψ, χ] at h2 ⊢
  unfold grdOneResHom at h2 ⊢
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue] at h2 ⊢
  rw [IsLocalRing.ResidueField.map_residue] at h2 ⊢
  exact h2

end G
end PadicSections
