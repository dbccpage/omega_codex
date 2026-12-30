import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
private theorem top (f : ℂˣ →₀ ℂ) (ε : ℝ) (n₀ : ℕ) (x : ℂˣ) (hx : x ∈ f.support) (hm : ∀ y ∈ f.support, ‖(y : ℂ)‖ ≤ ‖(x : ℂ)‖)
    (h : ∀ n, n₀ ≤ n → ‖ev f n‖ ≤ ε * ‖(x : ℂ)‖ ^ n) : ‖f x‖ ≤ ε := by
  have x0 : 0 < ‖(x : ℂ)‖ := norm_pos_iff.2 x.ne_zero
  set D := ∑ y ∈ f.support.erase x, ‖f y * ((y : ℂ) / x) ^ n₀ / ((y : ℂ) / x - 1)‖ * 2
  have key : ∀ N : ℕ, N * ‖f x‖ ≤ N * ε + D := by
    intro N
    have e : (N : ℂ) * f x = ∑ n ∈ Finset.range N, ev f (n₀ + n) / (x : ℂ) ^ (n₀ + n) -
        ∑ y ∈ f.support.erase x, f y * ((y : ℂ) / x) ^ n₀ / ((y : ℂ) / x - 1) * (((y : ℂ) / x) ^ N - 1) := by
      simp only [ev, Finsupp.sum, Finset.sum_div]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hx, eq_sub_iff_add_eq]
      congr 1
      · simp [mul_div_assoc]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : (y : ℂ) / x ≠ 1 := fun e => (Finset.mem_erase.1 hy).1 (Units.ext ((div_eq_one_iff_eq x.ne_zero).1 e))
        simp_rw [mul_div_assoc, ← div_pow, pow_add, ← mul_assoc]
        rw [← Finset.mul_sum, geom_sum_eq this]
        ring
    have : (N : ℝ) * ‖f x‖ = ‖(N : ℂ) * f x‖ := by simp
    rw [this, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)))
    · refine (Finset.sum_le_card_nsmul _ _ ε fun n _ => ?_).trans (by simp)
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos x0 _)]
      exact h _ (by omega)
    · rw [norm_mul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      have : ‖((y : ℂ) / x) ^ N‖ ≤ 1 := by
        rw [norm_pow, norm_div]
        exact pow_le_one₀ (by positivity) ((div_le_one x0).2 (hm y (Finset.mem_of_mem_erase hy)))
      rw [norm_one]; linarith
  by_contra hc
  have hc : 0 < ‖f x‖ - ε := by linarith [not_le.1 hc]
  obtain ⟨N, hN⟩ := exists_nat_gt (D / (‖f x‖ - ε))
  rw [div_lt_iff₀ hc] at hN
  nlinarith [key N]
theorem e3_holds : E3 := by
  intro f ε n₀ h
  have h1 : ∀ x ∈ f.support, ‖(x : ℂ)‖ ≤ 1 := by
    intro y hy
    obtain ⟨x, hx, hm⟩ := Finset.exists_max_image f.support (fun y => ‖(y : ℂ)‖) ⟨y, hy⟩
    refine (hm y hy).trans ?_
    by_contra hc
    have hp : 0 < ‖f x‖ := norm_pos_iff.2 (Finsupp.mem_support_iff.1 hx)
    obtain ⟨n₁, hn⟩ := eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt (not_le.1 hc)).eventually_ge_atTop (ε / (‖f x‖ / 2)))
    have := top f (‖f x‖ / 2) (max n₀ n₁) x hx hm fun n hn' => (h n (le_of_max_le_left hn')).trans (by
      have := hn n (le_of_max_le_right hn')
      rwa [div_le_iff₀' (by positivity)] at this)
    linarith
  exact fun x hx => ⟨h1 x hx, fun e => top f ε n₀ x hx (fun y hy => e ▸ h1 y hy) fun n hn => by simpa [e] using h n hn⟩
end PadicSections.G.FunctionFieldLanglands
