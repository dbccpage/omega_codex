import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology Matrix
noncomputable section

theorem tendsto_zero_of_recursive_inequality (w m : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (h : q < 1) (hm0 : ∀ j, 0 ≤ m j) (h0 : m 0 ≤ 1)
    (hwF : ∀ a, w (a + 1) ≤ q) (hw : Tendsto w atTop (𝓝 0))
    (hrec : ∀ j, 1 ≤ j → ∀ B, 0 ≤ B → (∀ a < j, w (a + 1) * m (j - (a + 1)) ≤ B) → m j ≤ B) :
    Tendsto m atTop (𝓝 0) := by
  have hA : ∀ j, m j ≤ 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h0
    · refine hrec j hj 1 zero_le_one fun a ha => ?_
      calc _ ≤ q * 1 := mul_le_mul (hwF a) (ih _ (by omega)) (hm0 _) hq0
        _ ≤ 1 := by linarith
  have hB : ∀ ε > 0, ∃ N, ∀ j ≥ N, m j ≤ ε := by
    intro ε hε
    obtain ⟨A, hA'⟩ := eventually_atTop.mp (hw.eventually (gt_mem_nhds hε))
    have hind : ∀ n : ℕ, ∀ j ≥ n * (A + 1), m j ≤ max (q ^ n) ε := by
      intro n
      induction n with
      | zero => intro j _; rw [pow_zero]; exact (hA j).trans (le_max_left _ _)
      | succ n ihn =>
        intro j hj
        have hsplit : (n + 1) * (A + 1) = n * (A + 1) + (A + 1) := by ring
        have hj1 : 1 ≤ j := by omega
        refine hrec j hj1 _ (le_max_of_le_right hε.le) fun a ha => ?_
        by_cases haA : a + 1 < A
        · have h1 := ihn (j - (a + 1)) (by omega)
          calc _ ≤ q * max (q ^ n) ε := mul_le_mul (hwF a) h1 (hm0 _) hq0
            _ ≤ max (q ^ (n + 1)) ε := by
              rcases le_total (q ^ n) ε with h' | h'
              · rw [max_eq_right h']
                exact le_max_of_le_right (mul_le_of_le_one_left hε.le h.le)
              · rw [max_eq_left h', pow_succ, mul_comm]
                exact le_max_left _ _
        · calc _ ≤ ε * 1 := mul_le_mul (hA' (a + 1) (not_lt.mp haA)).le (hA _) (hm0 _) hε.le
            _ ≤ max (q ^ (n + 1)) ε := by rw [mul_one]; exact le_max_right _ _
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h
    exact ⟨n * (A + 1), fun j hj => (hind n j hj).trans (max_le hn.le le_rfl)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm0 j)]
  exact (hN j hj).trans_lt (half_lt_self hε)

end
end AbsoluteGrothendieck.ConstantClassPlane
