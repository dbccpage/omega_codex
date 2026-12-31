import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.SpanReduction
import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.Nilpotence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace BaseSubringElement

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval LocalizedSubring MonicDenominatorReduction

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

theorem exists_pow_mul_mem_thetaSpan (hX : X.IsFrobeniusLevelData) {n0 : ℕ} {x0 : Fin X.t → ℕ} (hG : X.Good n0 x0) (hC : IsIntegralLiftChoice X La S)
    (D : Polynomial X.Wk) (hD : X.NzP D) :
    ∃ m0 : ℕ, ∀ r ∈ R0 X La, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * r ∈ ThetaIterateSpan X n0 x0 D La := by
  have OmE : ∀ z ∈ ThetaIterateSpan X n0 x0 D La, (X.Dt.y * X.EvalAtCoordinate X.D0) * z ∈ ThetaIterateSpan X n0 x0 D La := by
    intro z hz; rw [ThetaImageClearingDenominators.E_eq]; exact aeval_y_mul_mem_Om hX n0 x0 D hC _ hz
  obtain ⟨m0, hm0⟩ := PsiBaseSubring.unif La
    (fun l C => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * l ∈ ThetaIterateSpan X n0 x0 D La)
    (fun l C h => by rw [pow_succ', mul_assoc]; exact OmE _ h)
    (fun l _ => ThetaImageClearingDenominators.a6 hX hG hC D hD l)
  refine ⟨m0, fun r hr => ?_⟩
  refine Submodule.span_induction
    (p := fun r _ => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * r ∈ ThetaIterateSpan X n0 x0 D La) ?_ ?_ ?_ ?_ hr
  · rintro z ⟨j, l, hl, rfl⟩
    rw [mul_left_comm]; exact y_pow_mul_mem_Om hX n0 x0 D hC j (hm0 l hl)
  · rw [mul_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
  · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem a7P : ThetaNilpotence.A7P := by
  intro X hX n0 x0 hG La S hC D hD a M
  obtain ⟨m0, hm0⟩ := exists_pow_mul_mem_thetaSpan hX hG hC D hD
  obtain ⟨c, hc⟩ := ThetaImageClearingDenominators.exists_pow_mul_mem_of_clearing_denominators hC a
  set K := m0 + c + 1 with hK
  set L := K * (X.D0.natDegree + 1)
  have key : ∀ j : ℕ, ∃ w : Fin L × La → X.Wk, S ^ j * a -
      (∑ x, w x • (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A) * a)) ∈ ThetaIterateSpan X n0 x0 D La := by
    intro j
    obtain ⟨w, r', hr', e⟩ := red_R0 hX hC K (by omega) (S ^ j) (pow_mem' hC (S_mem hC) j)
    refine ⟨w, ?_⟩
    have e2 : S ^ j * a - (∑ x, w x • (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A) * a)) =
        (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * ((X.Dt.y * X.EvalAtCoordinate X.D0) * (r' * ((X.Dt.y * X.EvalAtCoordinate X.D0) ^ c * a))) := by
      rw [e, add_mul, Finset.sum_mul]
      simp only [smul_mul_assoc]
      have hEK : (X.Dt.y * X.EvalAtCoordinate X.D0) ^ K = (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m0 * (X.Dt.y * X.EvalAtCoordinate X.D0) *
          (X.Dt.y * X.EvalAtCoordinate X.D0) ^ c := by rw [hK]; ring
      rw [add_sub_cancel_left, hEK]; ring
    rw [e2]
    exact hm0 _ (mul_mem' hC (PsiBaseSubring.E_R0 hC) (mul_mem' hC hr' hc))
  choose W hW using key
  have := WittQuotientFinite.W_finite hX
  obtain ⟨k1, k2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => W ((M + 1) * k))
  have fin : ∀ k1 k2 : ℕ, k1 < k2 → W ((M + 1) * k1) = W ((M + 1) * k2) →
      ∃ N, M ≤ N ∧ a - S ^ N * a ∈ TT hX n0 x0 D hC := by
    intro k1 k2 hlt heq
    refine ⟨(M + 1) * (k2 - k1), ?_, (M + 1) * k1, ?_⟩
    · have : 1 ≤ k2 - k1 := by omega
      nlinarith
    · have e3 : S ^ ((M + 1) * k1) * (a - S ^ ((M + 1) * (k2 - k1)) * a) =
          (S ^ ((M + 1) * k1) * a - (∑ x, W ((M + 1) * k1) x •
            (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A) * a))) -
          (S ^ ((M + 1) * k2) * a - (∑ x, W ((M + 1) * k2) x •
            (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A) * a))) := by
        rw [heq, mul_sub, ← mul_assoc, ← pow_add, show (M + 1) * k1 + (M + 1) * (k2 - k1) =
          (M + 1) * k2 by rw [← mul_add]; congr 1; omega]
        abel
      rw [e3]; exact sub_mem (hW _) (hW _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact fin k1 k2 h heq
  · exact fin k2 k1 h heq.symm

end BaseSubringElement
end Hzk
end G
end PadicSections
