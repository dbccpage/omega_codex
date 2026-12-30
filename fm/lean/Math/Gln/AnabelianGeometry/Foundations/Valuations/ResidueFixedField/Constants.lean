import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.ResidueMap

noncomputable section

namespace PadicSections
namespace G

open B

section CoreD1

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem grdOne2T1GenCoreD1_comm (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW : TowerValuationLiesOver O W) (M : IntermediateField L (twT k₁ L A l (Set.range S)))
    (h : valuationLiesOverAlong (grdOneIota (k₁ := k₁) M) O (W.comap M.val.toRingHom)) (c : IsLocalRing.ResidueField O) :
    grdOne2T1GenCorePsi W M (grdOneResHom (grdOneIota (k₁ := k₁) M) O (W.comap M.val.toRingHom) h c) =
      baseResidueToAlgebraicClosure W (constantResidueToBaseResidue hW c) := by
  obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
  haveI := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) M) O (W.comap M.val.toRingHom) h
  have e1 : grdOneResHom (grdOneIota (k₁ := k₁) M) O (W.comap M.val.toRingHom) h (IsLocalRing.residue O c0) =
      IsLocalRing.residue _ (grdOneLoc _ O _ h c0) := IsLocalRing.ResidueField.map_residue _ _
  rw [e1, grdOne2T1GenCorePsi_res]
  haveI := grdOneLoc_isLocalHom (algebraMap k₁ L) O (towerRingComapBase W) (valuationLiesOverAlong_towerRingComapBase hW)
  have e2 : constantResidueToBaseResidue hW (IsLocalRing.residue O c0) =
      IsLocalRing.residue _ (grdOneLoc _ O _ (valuationLiesOverAlong_towerRingComapBase hW) c0) := IsLocalRing.ResidueField.map_residue _ _
  rw [e2]
  haveI := grdOneLoc_isLocalHom (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl)
  have e3 : grdOneLM W (IsLocalRing.residue _ (grdOneLoc _ O _ (valuationLiesOverAlong_towerRingComapBase hW) c0)) =
      IsLocalRing.residue _ (grdOneLoc _ _ _ (fun _ => Iff.rfl) (grdOneLoc _ O _ (valuationLiesOverAlong_towerRingComapBase hW) c0)) :=
    IsLocalRing.ResidueField.map_residue _ _
  simp only [baseResidueToAlgebraicClosure, RingHom.comp_apply, e3, grdOneRed]
  rfl

end CoreD1

end G
end PadicSections
