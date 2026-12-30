import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.HeightInvariance

noncomputable section

open Classical

namespace PadicSections.G.HeightMain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeHeight

theorem algebraicBaseChangeProperty_of : AlgebraicBaseChangeProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h' T' hT'
  refine ⟨hom_eq T T', fun u u' => ?_⟩
  unfold ZarhinThetaJacobians.IsHeightPairingAdjoint
  rw [hom_eq, hom_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun τ => imp_congr_right fun _ => ?_
  refine forall_congr' fun y => forall_congr' fun v => forall_congr' fun y' => forall_congr' fun v' => ?_
  have e1 := overBaseChange_iff (k := k) T τ y
  have e2 := overBaseChange_iff (k := k) T' τ y'
  have e3 := ht_eq (k := k) T' τ (v' + y')
  have e4 := ht_eq (k := k) T' τ (v' - y')
  have e5 := ht_eq (k := k) T τ (y + v)
  have e6 := ht_eq (k := k) T τ (y - v)
  exact imp_congr e1 (imp_congr e2 (imp_congr Iff.rfl (imp_congr Iff.rfl (by rw [e3, e4, e5, e6]; exact Iff.rfl))))

end PadicSections.G.HeightMain
