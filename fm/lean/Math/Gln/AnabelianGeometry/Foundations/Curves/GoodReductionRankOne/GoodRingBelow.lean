import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FixedFieldFinite
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.ReductionBelow
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.ReductionIsGood
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots

noncomputable section

namespace PadicSections
namespace G

open B

theorem goodRingBelowUnramifiedLayer_of_isOpen (hA : UnramifiedKernelIsOpen) : GoodRingBelowUnramifiedLayer := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN hle u h hu
  have hfin0 := (grdOne2N0_of hA hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN).2
  obtain ⟨W, hWu⟩ := exists_valuationSubring_comap_eq₈ (IntermediateField.fixedField (grdOneH0 (l := l) N)).val.toRingHom u
  have hWo : TowerValuationLiesOver O W := by
    intro c
    have := (hu.1 c)
    rw [← hWu, ValuationSubring.mem_comap] at this
    exact this
  have hred0 : isNonconstantReductionOver (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O (W.comap (IntermediateField.fixedField (grdOneH0 (l := l) N)).val.toRingHom) := by
    rw [hWu]
    obtain ⟨hov, hF, -⟩ := hu
    refine ⟨hov, fun hs => ?_⟩
    letI := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N))) O u hov).toAlgebra
    obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hF
    obtain ⟨c, rfl⟩ := hs x
    exact hx (isAlgebraic_algebraMap c)
  have hred := reduction_descends_to_sublayer hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hWo N _ hfin0 hle hred0
  obtain ⟨gW, hgW⟩ := layerReductionIsGood_holds hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hWo N hN hred
  refine ⟨gW, ?_⟩
  have e : u.comap (IntermediateField.inclusion hle).toRingHom = W.comap N.val.toRingHom := by
    rw [← hWu, ValuationSubring.comap_comap]
    rfl
  rw [e]
  exact hgW

end G
end PadicSections
