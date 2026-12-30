import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part04

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField
theorem not_forall_goodReduction_genus_lt_two {q : ℕ} (h : q.Prime) (o : q ≠ 2) : ¬ ForallCurveWithGoodReduction fun p _ g _ _ _ _ _ _ _ => p = q → g < 2 := fun H => ProPGrothendieck.CurveTowers.M.cm_holds q h o
  fun p _ Y T v D x f na vc _ dx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oy e _ => (H p T.KK v D _ Y.odd na vc Y.g x f.1 (tower_isGalois_fixedField_top T) dx oy.1 e).not_ge Y.sf.1
theorem trivialCovering_mem {q : ℕ} (h : q.Prime) (o : q ≠ 2) : ¬ ForallUnramifiedInertiaFreeCovering fun p _ _ _ _ _ _ _ _ _ => p ≠ q := fun H => not_forall_goodReduction_genus_lt_two h o fun p _ F _ _ v D L a b c g x d e f i j =>
  (H p F v D L a b c g x d e f i L g le_rfl d (by simp) (fun σ => ⟨fun a m => (σ.commutes ⟨a, m⟩).symm ▸ m, fun _ a m => σ.commutes ⟨a, m⟩⟩) j).elim
theorem a1_mem (rd : ReductionDivisorsAndGenus) {q : ℕ} (h : q.Prime) (o : q ≠ 2) : ¬ A1 fun p g _ _ _ _ _ _ _ => p = q → g < 2 := fun H => not_forall_goodReduction_genus_lt_two h o fun p _ F _ _ v D L a b c g x d e f i j => by
  obtain ⟨⟨k, _, ρ, r⟩, u⟩ := rc_holds p
  obtain ⟨_, _, -⟩ := u k ρ r
  obtain ⟨Y, δ, s, w⟩ := reductionExists_of_reductionBasicStatement rc_holds p F v D L a b c g x d f i.1 k ρ r
  have m := i.1.1
  have o1 : s 1 = 1 := by
    have t := w.1 1 (one_mem _) 1 (one_mem _) (by simp) (by simp)
    exact mul_left_cancel₀ (fun z => by simpa using t.2.2.1.1 z) (by simpa using t.2.1.symm)
  have z : δ (s x) = 1 := by rw [(w.1 x m.1 x m.1 m.2.1 m.2.1).2.2.2, f, o1]
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := hs_holds p k Y δ _ z
  exact H p k Y δ _ z g t K (rd p F v D L a b c g x d e f i k ρ Y δ s K r w hK).1 ht hK j
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
