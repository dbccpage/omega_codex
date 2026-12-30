import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ResidueFieldClosed

noncomputable section

namespace PadicSections
namespace G

theorem isReduction_of_le_layer {k₁ L M : Type} [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L]
    [Field M] [Algebra L M] (O : ValuationSubring k₁) (W : ValuationSubring M)
    (N N' : IntermediateField L M) [FiniteDimensional L N']
    (h' : isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom)) :
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineBAlgCl_holds k₁ O inferInstance
  obtain ⟨ho', hns⟩ := h'
  have hovM : valuationLiesOverAlong ((algebraMap L M).comp (algebraMap k₁ L)) O W := fun c => ho' c
  have ho : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) := fun c => hovM c
  refine ⟨ho, fun hsurj => hns ?_⟩
  have hs : ∀ a : L, algebraMap L M a ∈ W → ∃ c ∈ O,
      W.valuation (algebraMap L M a - algebraMap L M (algebraMap k₁ L c)) < 1 := by
    intro a ha
    let w := W.comap N.val.toRingHom
    let x : w := ⟨algebraMap L N a, ha⟩
    obtain ⟨t, ht⟩ := hsurj (IsLocalRing.residue w x)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective t
    refine ⟨c, c.2, ?_⟩
    haveI := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O w ho
    have e1 : grdOneResHom (grdOneIota (k₁ := k₁) N) O w ho (IsLocalRing.residue O c) =
        IsLocalRing.residue w (grdOneLoc (grdOneIota (k₁ := k₁) N) O w ho c) :=
      IsLocalRing.ResidueField.map_residue _ c
    rw [e1] at ht
    have h2 : IsLocalRing.residue w (grdOneLoc (grdOneIota (k₁ := k₁) N) O w ho c - x) = 0 := by
      rw [map_sub, ht, sub_self]
    have h3 := (ValuationSubring.valuation_lt_one_iff w _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h2)
    have h4 := (valuation_comap_lt_one_iff_map₂ N.val.toRingHom W _).1 h3
    have h5 : W.valuation (algebraMap L M a - algebraMap L M (algebraMap k₁ L c)) =
        W.valuation (N.val.toRingHom ((grdOneLoc (grdOneIota (k₁ := k₁) N) O w ho c - x : w) : N)) := by
      rw [← Valuation.map_neg]; congr 1; simp [x, grdOneLoc, grdOneIota]
    rw [h5]; exact h4
  intro ybar
  let w' := W.comap N'.val.toRingHom
  obtain ⟨Y, rfl⟩ := IsLocalRing.residue_surjective ybar
  have hyW : N'.val.toRingHom (Y : N') ∈ W := Y.2
  have hyA : IsAlgebraic L (N'.val (Y : N')) := (Algebra.IsAlgebraic.isAlgebraic (Y : N')).algHom N'.val
  obtain ⟨c, hc, hlt⟩ := exists_const_residue_of_isAlgebraic O W hovM hs _ hyW hyA
  refine ⟨IsLocalRing.residue O ⟨c, hc⟩, ?_⟩
  haveI := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N') O w' ho'
  rw [show grdOneResHom (grdOneIota (k₁ := k₁) N') O w' ho' (IsLocalRing.residue O ⟨c, hc⟩) =
      IsLocalRing.residue w' (grdOneLoc (grdOneIota (k₁ := k₁) N') O w' ho' ⟨c, hc⟩) from
    IsLocalRing.ResidueField.map_residue _ _]
  rw [← sub_eq_zero, ← map_sub]
  apply (IsLocalRing.residue_eq_zero_iff _).2
  apply (ValuationSubring.valuation_lt_one_iff w' _).2
  apply (valuation_comap_lt_one_iff_map₂ N'.val.toRingHom W _).2
  rw [← Valuation.map_neg]
  convert hlt using 2
  simp [grdOneLoc, grdOneIota]

theorem reduction_descends_to_sublayer : ReductionRestrictsToReduction := by
  intro _ p l n g _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W _ N N' hfin _ h'
  exact isReduction_of_le_layer O W N N' h'
