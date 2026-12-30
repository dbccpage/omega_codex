import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.BaseLayer
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueInclusion

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2Abv_count {l a b x : ℕ} (hl : 1 < l) (h : l ^ (2 * a) * x = l ^ (2 * b)) :
    2 * a ≤ 2 * b ∧ x = l ^ (2 * b - 2 * a) := by
  have hd : l ^ (2 * a) ∣ l ^ (2 * b) := ⟨x, h.symm⟩
  have hab : 2 * a ≤ 2 * b := (Nat.pow_dvd_pow_iff_le_right hl).1 hd
  refine ⟨hab, ?_⟩
  have hpos : 0 < l ^ (2 * a) := pow_pos (by omega) _
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h, ← pow_add]
  congr 1
  omega

theorem grdOne2Abv_of (hCnt : UnramifiedKernelIndex) (hR4 : GoodReductionGeneraSumEq) (hE : ExistsTowerRingOverLayerRing)
    (hF : RingsAboveCorrespondToCosets) (hG : RingAboveGoodOfGenus) : GoodRingsAboveInUnramifiedLayer := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hGr O hO hIn N hN hle gN hgen v gv hv
  refine ⟨?_, hG hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN hle v gv hv⟩
  obtain ⟨W, hWO, hWv⟩ := hE hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN hle v gv hv
  have exists_place_above₆ := hF hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN hle W hWO
  rw [hWv] at exists_place_above₆
  rw [exists_place_above₆]
  obtain ⟨hle0, hcnt⟩ := hCnt hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN gN hgen
  have hr4 := (hR4 hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN gN hgen).2.1 W hWO gv
    (by rw [hWv]; exact hv)
  have hK1 : grdOneH0 (l := l) N ≤ (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N := le_sup_right
  have hK2 : (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N ≤ grdOneH N := sup_le inf_le_right hle0
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hK1 hK2
  rw [hr4, hcnt] at hmul
  have hgv0 : 0 ≤ gv := by
    obtain ⟨h, hf, hg⟩ := hv
    letI := (grdOneResHom (grdOneIota (k₁ := k₁) N) O v h).toAlgebra
    exact UltralimitFunctionField.genus_nonneg_of_isAlgClosed₂ (grdDataExGlueA_algClosed O) hf hg
  obtain ⟨hab, hx⟩ := grdOne2Abv_count hl.one_lt hmul
  rw [hx]
  congr 1
  omega

end G
end PadicSections
