import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.NormOneUnits.Binomial
namespace PadicSections.G.PadicUnitGroups
theorem norm_add_one_pow_sub_one_le {l : ℕ} [hl : Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (x : ℂ_[l])
    (hx : ‖x‖ ≤ r) : ‖(x + 1) ^ l - 1‖ ≤ max (r ^ (l - 1)) (l : ℝ)⁻¹ * ‖x‖ := by
  have hx1 : ‖x‖ ≤ 1 := hx.trans hr.le
  have hb := norm_add_one_pow_sub_one_sub_pow_le₂ x hx1
  have e : (x + 1) ^ l - 1 = ((x + 1) ^ l - 1 - x ^ l) + x ^ l := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact hb.trans (by gcongr; exact le_max_right _ _)
  · have hl2 : (l - 1) + 1 = l := by have := hl.out.one_lt; omega
    calc ‖x ^ l‖ = ‖x‖ ^ (l - 1) * ‖x‖ := by rw [norm_pow, ← pow_succ, hl2]
      _ ≤ max (r ^ (l - 1)) (l : ℝ)⁻¹ * ‖x‖ := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (le_max_left _ _)
theorem eq_one_of_pow_succ_eq_of_norm_sub_one_le {l : ℕ} [hl : Fact l.Prime] (r : ℝ) (hr : r < 1) (w : ℕ → ℂ_[l])
    (hw : ∀ n, ‖w n - 1‖ ≤ r) (hs : ∀ n, w (n + 1) ^ l = w n) : ∀ n, w n = 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hw 0)
  set c := max (r ^ (l - 1)) (l : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := le_max_of_le_right (by positivity)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hc1 : c < 1 := max_lt (pow_lt_one₀ hr0 hr (by have := hl.out.one_lt; omega))
    (inv_lt_one_of_one_lt₀ hl1)
  have key : ∀ j n, ‖w n - 1‖ ≤ c ^ j * r := by
    intro j
    induction j with
    | zero => intro n; simpa using hw n
    | succ j ih =>
      intro n
      have h1 := norm_add_one_pow_sub_one_le r hr0 hr (w (n + 1) - 1) (hw _)
      rw [sub_add_cancel, hs] at h1
      calc ‖w n - 1‖ ≤ c * ‖w (n + 1) - 1‖ := h1
        _ ≤ c * (c ^ j * r) := by gcongr; exact ih _
        _ = c ^ (j + 1) * r := by ring
  intro n
  have ht : Filter.Tendsto (fun j : ℕ => c ^ j * r) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const r
  have h0 : ‖w n - 1‖ ≤ 0 := ge_of_tendsto' ht (fun j => key j n)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
theorem norm_sub_le_max_padicComplex₃ {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
theorem norm_sub_one_lt_of_norm_pow_sub_one_lt {l : ℕ} [hl : Fact l.Prime] (u : ℂ_[l]) (hu : ‖u‖ ≤ 1)
    (h : ‖u ^ l - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have hx1 : ‖u - 1‖ ≤ 1 := by
    refine (norm_sub_le_max_padicComplex₃ _ _).trans (max_le hu (by simp))
  have hb := norm_add_one_pow_sub_one_sub_pow_le₂ (u - 1) hx1
  rw [sub_add_cancel] at hb
  have e : (u - 1) ^ l = (u ^ l - 1) - (u ^ l - 1 - (u - 1) ^ l) := by ring
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have h2 : ‖(u - 1) ^ l‖ < 1 := by
    rw [e]
    refine (norm_sub_le_max_padicComplex₃ _ _).trans_lt (max_lt h ?_)
    calc _ ≤ (l : ℝ)⁻¹ * ‖u - 1‖ := hb
      _ ≤ (l : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hl1
  rw [norm_pow] at h2
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hl.out.ne_zero).mp h2
end PadicSections.G.PadicUnitGroups
