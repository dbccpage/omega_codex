import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ChainInequality.ChainInduction
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
noncomputable section

theorem hh_eq_one_sub_L (N : ℕ) (hn : (4 : ℝ) ≤ N) : hh N = 1 - quarterLogOdds N 2 := by
  unfold hh quarterLogOdds
  rw [Real.log_div (by linarith) (by norm_num)]
  ring

theorem chain_inequality_holds : ChainTestVectorExists := by
  intro Y _ C h4 hsz hch
  classical
  have hn4 : (4 : ℝ) ≤ Fintype.card Y := by exact_mod_cast h4
  set n : ℝ := (Fintype.card Y : ℝ) with hn
  have hL2 : quarterLogOdds n 2 ≤ 0 := L_nonpos n 2 (by norm_num) (by linarith)
  rcases C.eq_empty_or_nonempty with hC | hC
  · refine ⟨0, by simp, ?_, by simp [hC]⟩
    rw [hh_eq_one_sub_L _ hn4]
    simp only [Pi.zero_apply]
    simp
    linarith
  obtain ⟨M, hM, hMmax, w, hw0, hwI, hwsq⟩ := exists_weights_along_chain n C
    (fun I hI => ⟨(hsz I hI).1, by rw [hn]; exact_mod_cast (hsz I hI).2⟩) hch hC
  have hx2 : (2 : ℝ) ≤ M.card := by exact_mod_cast (hsz M hM).1
  have h2x : 2 * (M.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast (hsz M hM).2
  have hnx : (0 : ℝ) < n - M.card := by linarith
  have hcc : (Mᶜ.card : ℝ) = n - M.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ M)]
  set s := sqrtBinomialVariance n M.card / (n - M.card) with hs
  refine ⟨fun y => if y ∈ M then w y else -s, ?_, ?_, ?_⟩
  · rw [← Finset.sum_add_sum_compl M]
    rw [Finset.sum_congr rfl (fun y hy => if_pos hy), hwI M hM,
      Finset.sum_congr rfl (fun y hy => if_neg (Finset.mem_compl.mp hy)), Finset.sum_const,
      nsmul_eq_mul, hcc, hs]
    field_simp
    ring
  · rw [← Finset.sum_add_sum_compl M]
    beta_reduce
    have e1 : ∑ y ∈ M, (if y ∈ M then w y else -s) ^ 2 = ∑ y ∈ M, w y ^ 2 :=
      Finset.sum_congr rfl (fun y hy => by rw [if_pos hy])
    have e2 : ∑ y ∈ Mᶜ, (if y ∈ M then w y else -s) ^ 2 = ∑ y ∈ Mᶜ, (-s) ^ 2 :=
      Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.mem_compl.mp hy)])
    rw [e1, e2, Finset.sum_const, nsmul_eq_mul, hcc]
    have hw2 : ∑ y ∈ M, w y ^ 2 = ∑ y, w y ^ 2 := by
      rw [← Finset.sum_add_sum_compl M (fun y => w y ^ 2)]
      have h0 : ∑ y ∈ Mᶜ, w y ^ 2 = 0 :=
        Finset.sum_eq_zero (fun y hy => by rw [hw0 y (Finset.mem_compl.mp hy)]; ring)
      rw [h0, add_zero]
    have hs2 : (n - M.card) * (-s) ^ 2 = (M.card : ℝ) / n := by
      rw [neg_sq, hs, div_pow, sqrtBinomialVariance_sq n _ (by linarith) (by linarith)]
      field_simp
    rw [hw2, hs2, hh_eq_one_sub_L _ hn4]
    have := L_nonpos n M.card (by linarith) h2x
    linarith
  · intro I hI
    have hI2 : 2 * (I.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast (hsz I hI).2
    rw [Finset.sum_congr rfl (fun y hy => if_pos (hMmax I hI hy)), hwI I hI,
      sqrtBinomialVariance_sq n _ (by positivity) (by linarith)]

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
