import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
private theorem aux {K : Type} [NormedField K] (ρ : ℝ) (hρ : 0 ≤ ρ) (x : K) (s : Finset K) : x ∉ s → ∀ (c : K → K) (B : ℝ) (n₀ : ℕ), c x ≠ 0 →
    (∀ n, n₀ ≤ n → ‖c x * x ^ n + ∑ y ∈ s, c y * y ^ n‖ ≤ B * ρ ^ n) → ‖x‖ ≤ ρ := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ c B n₀ hc h
    by_contra hx
    rw [not_le] at hx
    have x0 : 0 < ‖x‖ := hρ.trans_lt hx
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ x0.le) ((div_lt_one x0).2 hx)).const_mul B
    rw [mul_zero] at h1
    refine (norm_pos_iff.2 hc).not_ge (ge_of_tendsto h1 (Filter.eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos x0 n)]
    simpa using h n hn
  | insert a s ha ih =>
    intro hx c B n₀ hc h
    rw [Finset.mem_insert, not_or] at hx
    refine ih hx.2 (fun y => c y * (y - a)) (B * ρ + ‖a‖ * B) n₀ (mul_ne_zero hc (sub_ne_zero.2 hx.1)) fun n hn => ?_
    have e : c x * (x - a) * x ^ n + ∑ y ∈ s, c y * (y - a) * y ^ n =
        (c x * x ^ (n + 1) + ∑ y ∈ insert a s, c y * y ^ (n + 1)) - a * (c x * x ^ n + ∑ y ∈ insert a s, c y * y ^ n) := by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_congr rfl fun y _ => show c y * (y - a) * y ^ n = c y * y ^ (n + 1) - a * (c y * y ^ n) by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_left (h n hn) (norm_nonneg a)
    have h2 := h (n + 1) (by omega)
    rw [pow_succ ρ] at h2
    linarith
theorem e5_holds : E5 := by
  intro p _ f ρ n₀ h x hx
  have hρ : 0 ≤ ρ := by
    have := (norm_nonneg _).trans (h (2 * n₀ + 1) (by omega))
    exact (Odd.pow_nonneg_iff ⟨n₀, rfl⟩).1 this
  let c : PadicAlgCl p → PadicAlgCl p := fun y => if h : y = 0 then 0 else f (Units.mk0 y h)
  have hc : ∀ y : (PadicAlgCl p)ˣ, c y = f y := fun y => by simp [c]
  refine aux ρ hρ x.1 ((f.support.erase x).image Units.val) (by simp [Units.val_inj]) c 1 n₀ (by rw [hc]; simpa using hx) fun n hn => ?_
  rw [Finset.sum_image Units.val_injective.injOn, one_mul]
  simp only [hc]
  rw [Finset.add_sum_erase _ (fun y => f y * y.1 ^ n) hx]
  exact h n hn
end PadicSections.G.FunctionFieldLanglands
