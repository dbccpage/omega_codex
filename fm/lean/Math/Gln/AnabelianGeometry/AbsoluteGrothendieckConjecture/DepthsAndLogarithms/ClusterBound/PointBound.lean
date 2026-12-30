import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ClusterBound.WeightBound
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
open AbsoluteGrothendieck.ConfigurationProductFibres Finset
noncomputable section

variable {e : ℕ} {Y ι : Type} [Fintype Y] [Fintype ι]

theorem sum_weight_centred_indicators_nonpos [DecidableEq Y] {lam : Y → ℝ} (hlam : ∀ y, 0 ≤ lam y) {y0 j : Y} (hjy : j ≠ y0)
    (hL : ∀ y, lam y ≤ lam y0) (hY : 4 ≤ Fintype.card Y) :
    ∑ y, lam y * (((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y) *
      ((if y = j then (1:ℝ) else 0) - 1 / Fintype.card Y)) ≤ 0 := by
  have hn : (4:ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have hnu : (Fintype.card Y : ℝ) * (1 / Fintype.card Y) = 1 := by field_simp
  have hu0 : (0:ℝ) ≤ 1 / Fintype.card Y := by positivity
  have hu1 : (1:ℝ) / Fintype.card Y ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hB : ∑ y, lam y * (((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y) *
      ((if y = j then (1:ℝ) else 0) - 1 / Fintype.card Y)) ≤
      ∑ y, (lam y0 * (1 / Fintype.card Y) * (1 / Fintype.card Y) - (if y = y0 then
        (Fintype.card Y : ℝ) * (lam y0 * (1 / Fintype.card Y) * (1 / Fintype.card Y)) else 0)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h0 : y = y0
    · subst h0
      simp only [if_true, if_neg hjy.symm]
      refine le_of_eq ?_
      linear_combination (lam y * (1 / (Fintype.card Y : ℝ))) * hnu
    · by_cases h1 : y = j
      · subst h1
        simp only [if_true, if_neg h0, sub_zero]
        nlinarith [mul_nonneg (hlam y) (mul_nonneg hu0 (sub_nonneg.2 hu1)),
          mul_nonneg (hlam y0) (mul_self_nonneg (1 / (Fintype.card Y : ℝ)))]
      · simp only [if_neg h0, if_neg h1, sub_zero]
        nlinarith [mul_le_mul_of_nonneg_right (hL y) (mul_self_nonneg (1 / (Fintype.card Y : ℝ)))]
  refine hB.trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq']
  simp [Finset.card_univ]

theorem sum_clusters_through_point_le [DecidableEq Y] (hC : ChainTestVectorExists) (hY : 4 ≤ Fintype.card Y) {col : ι → Fin e}
    {I : ι → Finset Y} {a : ι → ℝ} {lam : Y → ℝ} (hcl : IsLaminarWeightedFamily col I a lam) {y0 : Y}
    (hL : ∀ y, lam y ≤ lam y0) (s : Fin e) :
    ∑ k, (if col k = s ∧ y0 ∈ I k then a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2 else 0) ≤
      (2 * e - 1) * (lam y0 * hh (Fintype.card Y)) / Fintype.card Y := by
  have hcl' := hcl
  obtain ⟨ha, hlam, -, hsz, hlin, hq⟩ := hcl'
  have hn : (4:ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have he : 1 ≤ e := s.pos
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hLh : 0 ≤ lam y0 * hh (Fintype.card Y) := mul_nonneg (hlam y0) (by linarith [one_le_hh hY])
  by_cases hex : ∃ k, col k = s ∧ y0 ∈ I k
  swap
  · rw [Finset.sum_eq_zero (fun k _ => if_neg (fun h => hex ⟨k, h⟩))]
    exact div_nonneg (mul_nonneg (by linarith) hLh) (by linarith)
  have hne : (univ.filter fun k => col k = s ∧ y0 ∈ I k).Nonempty := by
    obtain ⟨k, hk⟩ := hex; exact ⟨k, by simp [hk]⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ (fun k => (I k).card) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hmin
  obtain ⟨j, hj, hjy⟩ := Finset.exists_mem_ne (s := I k0) (by have := (hsz k0).1; omega) y0
  have hjall : ∀ k, col k = s → y0 ∈ I k → j ∈ I k := by
    intro k hc hy
    rcases hlin k0 k (hk0.1.trans hc.symm) with h | h | h
    · exact (Finset.disjoint_left.1 h hk0.2 hy).elim
    · exact h hj
    · rw [Finset.eq_of_subset_of_card_le h (hmin k ⟨hc, hy⟩)]; exact hj
  have hq' := hq (fun y => (if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)
    (fun y => (if y = j then (1:ℝ) else 0) - 1 / Fintype.card Y)
    (sum_indicator_sub_inv_card_eq_zero (by omega) y0) (sum_indicator_sub_inv_card_eq_zero (by omega) j)
  have hT : ∀ k, (if col k = s ∧ y0 ∈ I k then a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2
      else 0) ≤ a k * ((∑ y ∈ I k, ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)) *
        ∑ y ∈ I k, ((if y = j then (1:ℝ) else 0) - 1 / Fintype.card Y)) +
      1 / (Fintype.card Y : ℝ) * (((if y0 ∈ I k then clusterWeight I a k else 0) -
        (if col k = s ∧ y0 ∈ I k then clusterWeight I a k else 0)) + (if j ∈ I k then clusterWeight I a k else 0)) := by
    intro k
    rw [sum_finset_indicator_sub_inv_card, sum_finset_indicator_sub_inv_card]
    unfold clusterWeight
    have h2 : ((I k).card : ℝ) * 2 ≤ Fintype.card Y := by exact_mod_cast (by linarith [(hsz k).2])
    exact cluster_term_indicator_estimate (y0 ∈ I k) (j ∈ I k) (col k = s) (hjall k) (a k) _ _ _ (ha k) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith) (by ring)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) => hT k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq', Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hsum
  have e1 : ∑ k, (if y0 ∈ I k then clusterWeight I a k else 0) = ∑ s', colourPointWeight col I a s' y0 :=
    sum_ite_eq_sum_colour_fibres col (fun k => y0 ∈ I k) _
  have e3 : ∑ k, (if j ∈ I k then clusterWeight I a k else 0) = ∑ s', colourPointWeight col I a s' j :=
    sum_ite_eq_sum_colour_fibres col (fun k => j ∈ I k) _
  have e2 : ∑ k, (if col k = s ∧ y0 ∈ I k then clusterWeight I a k else 0) = colourPointWeight col I a s y0 := rfl
  rw [e1, e2, e3] at hsum
  have b1 : ∑ s', colourPointWeight col I a s' y0 - colourPointWeight col I a s y0 ≤ (e - 1) * (lam y0 * hh (Fintype.card Y)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_sub_cancel_left]
    have := Finset.sum_le_card_nsmul (univ.erase s) (fun s' => colourPointWeight col I a s' y0) _
      (fun s' _ => colourPointWeight_le_of_laminar hC hY hcl hL s' y0)
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub he, Nat.cast_one] at this
    exact this
  have b2 : ∑ s', colourPointWeight col I a s' j ≤ e * (lam y0 * hh (Fintype.card Y)) := by
    have := Finset.sum_le_card_nsmul univ (fun s' => colourPointWeight col I a s' j) _
      (fun s' _ => colourPointWeight_le_of_laminar hC hY hcl hL s' j)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hR := sum_weight_centred_indicators_nonpos hlam hjy hL hY
  calc _ ≤ _ := hsum
    _ ≤ 0 + 1 / (Fintype.card Y : ℝ) * ((e - 1) * (lam y0 * hh (Fintype.card Y)) +
          e * (lam y0 * hh (Fintype.card Y))) :=
        add_le_add hR (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity))
    _ = _ := by ring

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
