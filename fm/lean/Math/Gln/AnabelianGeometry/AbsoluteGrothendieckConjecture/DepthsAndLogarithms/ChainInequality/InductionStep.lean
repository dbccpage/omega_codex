import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ChainInequality.Monotonicity
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
noncomputable section

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem exists_weights_chain_base (n : ℝ) (a : Finset Y) (h2 : 2 ≤ a.card) (hn : 2 * (a.card : ℝ) ≤ n) :
    ∃ w : Y → ℝ, (∀ y, y ∉ a → w y = 0) ∧ ∑ y ∈ a, w y = sqrtBinomialVariance n a.card ∧
      ∑ y, w y ^ 2 ≤ 1 - (a.card : ℝ) / n + quarterLogOdds n a.card - quarterLogOdds n 2 := by
  have hx2 : (2 : ℝ) ≤ a.card := by exact_mod_cast h2
  have hx0 : (0 : ℝ) < a.card := by linarith
  refine ⟨fun y => if y ∈ a then sqrtBinomialVariance n a.card / a.card else 0, ?_, ?_, ?_⟩
  · intro y hy
    simp [hy]
  · rw [Finset.sum_congr rfl (fun y hy => if_pos hy), Finset.sum_const, nsmul_eq_mul]
    field_simp
  · have hsq : ∀ y, (if y ∈ a then sqrtBinomialVariance n a.card / a.card else 0) ^ 2
        = if y ∈ a then (sqrtBinomialVariance n a.card / a.card) ^ 2 else 0 := by
      intro y
      split_ifs <;> simp
    simp only [hsq]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_pow,
      sqrtBinomialVariance_sq n _ hx0.le (by linarith)]
    have hL := quarterLogOdds_mono n 2 a.card (by norm_num) hx2 (by linarith)
    have : (a.card : ℝ) * ((a.card : ℝ) * (1 - (a.card : ℝ) / n) / (a.card : ℝ) ^ 2)
        = 1 - (a.card : ℝ) / n := by
      field_simp
    linarith

theorem exists_weights_chain_step (n : ℝ) (M a : Finset Y) (hMa : M ⊆ a) (hlt : M.card < a.card) (h2 : 2 ≤ M.card)
    (hn : 2 * (a.card : ℝ) ≤ n) (w : Y → ℝ) (hw0 : ∀ y, y ∉ M → w y = 0)
    (hwM : ∑ y ∈ M, w y = sqrtBinomialVariance n M.card) :
    ∃ w' : Y → ℝ, (∀ y, y ∉ a → w' y = 0) ∧ (∀ y ∈ M, w' y = w y) ∧
      ∑ y ∈ a, w' y = sqrtBinomialVariance n a.card ∧
      ∑ y, w' y ^ 2 ≤ ∑ y, w y ^ 2 + (quarterLogOddsSubRatio n a.card - quarterLogOddsSubRatio n M.card) := by
  have hx2 : (2 : ℝ) ≤ M.card := by exact_mod_cast h2
  have hlt' : (M.card : ℝ) < a.card := by exact_mod_cast hlt
  have hd : (0 : ℝ) < (a.card : ℝ) - M.card := by linarith
  have hc : ((a \ M).card : ℝ) = (a.card : ℝ) - M.card := by
    have := Finset.card_sdiff_add_card_eq_card hMa
    rw [← this]
    push_cast
    ring
  set t := (sqrtBinomialVariance n a.card - sqrtBinomialVariance n M.card) / ((a.card : ℝ) - M.card) with ht
  refine ⟨fun y => w y + if y ∈ a \ M then t else 0, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyM : y ∉ M := fun h => hy (hMa h)
    simp [hw0 y hyM, hy]
  · intro y hy
    simp [hy]
  · rw [Finset.sum_add_distrib, ← Finset.sum_subset hMa (fun y _ hy => hw0 y hy), hwM,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const,
      nsmul_eq_mul, hc, ht]
    field_simp
    ring
  · have hsq : ∀ y, (w y + if y ∈ a \ M then t else 0) ^ 2
        = w y ^ 2 + if y ∈ a \ M then t ^ 2 else 0 := by
      intro y
      by_cases hy : y ∈ a \ M
      · have : w y = 0 := hw0 y (Finset.mem_sdiff.mp hy).2
        simp [hy, this]
      · simp [hy]
    simp only [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hc]
    have hk := auxiliary_key_relation n M.card a.card (by linarith) hlt' (by linarith)
    have e : ((a.card : ℝ) - M.card) * t ^ 2
        = (sqrtBinomialVariance n a.card - sqrtBinomialVariance n M.card) ^ 2 / ((a.card : ℝ) - M.card) := by
      rw [ht]
      field_simp
    have : ((a.card : ℝ) - M.card) * t ^ 2 ≤ quarterLogOddsSubRatio n a.card - quarterLogOddsSubRatio n M.card := by
      rw [e, div_le_iff₀ hd]
      linarith
    linarith

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
