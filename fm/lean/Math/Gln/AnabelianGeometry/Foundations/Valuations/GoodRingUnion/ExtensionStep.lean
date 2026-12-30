import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GoodRingUnion.Extension
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem isReduction_of_good_ring {k₁ F : Type} [Field k₁] [Field F] (ι : k₁ →+* F) (O : ValuationSubring k₁)
    (w : ValuationSubring F) (g : ℤ) (h : grdOneGood ι O w g) : isNonconstantReductionOver ι O w := by
  obtain ⟨hov, hF, -⟩ := h
  refine ⟨hov, fun hs => ?_⟩
  letI := (grdOneResHom ι O w hov).toAlgebra
  obtain ⟨x, hx, -⟩ := hF.2.1
  obtain ⟨a, ha⟩ := hs x
  apply hx
  have : algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) a = x := ha
  rw [← this]
  exact isAlgebraic_algebraMap a

theorem grdOne2UnionUp_of (hGood : LayerReductionIsGood) (hK2b : ReductionGenusMonotone) : RingOverGoodRingIsGood := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N N' hN hN' h gN hg hgen w hw u hu
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₆ N'.val.toRingHom u
  have hWN : W.comap N.val.toRingHom = w := by
    rw [← hu, ← hW]
    ext x
    simp only [ValuationSubring.mem_comap]
    rfl
  have hOv : TowerValuationLiesOver O W := by
    intro c
    obtain ⟨hov, -⟩ := hw
    rw [← hov c, ← hWN, ValuationSubring.mem_comap]
    rfl
  have hwg := hw
  rw [← hWN] at hwg
  have hr : isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) :=
    isNonconstantReductionOver_of_le O W N N' h (isReduction_of_good_ring _ O _ gN hwg)
  obtain ⟨gW, hgW⟩ := hGood hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hOv N' hN'.1 hr
  have hle := hK2b hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hOv N N' hN'.1 h gN gW hwg hgW
  refine ⟨gW, by omega, ?_⟩
  rw [← hW]
  exact hgW

theorem grdOne2Union_of_leaves (hR5 : GaloisLayerUniqueGoodReduction) (hD2 : GoodReductionGenusSumLe) (hGood : LayerReductionIsGood)
    (hK2b : ReductionGenusMonotone) : ExistsRingGoodOnPositiveGenusLayers :=
  grdOne2Union_of_up hR5 hD2 (grdOne2UnionUp_of hGood hK2b)

end G
end PadicSections
