import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.normUnit

section gen
variable {K L : Type*} [NormedField K] [NormedField L]

theorem map_lt_one (f : K →+* L) (hf : Continuous f) {x : K} (hx : ‖x‖ < 1) : ‖f x‖ < 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have h2 : Filter.Tendsto (fun n : ℕ => f x ^ n) Filter.atTop (nhds 0) := by
    have := (hf.tendsto 0).comp h1
    simpa [Function.comp_def, map_pow, map_zero] using this
  have h3 := h2.eventually (Metric.ball_mem_nhds (0 : L) one_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h3
  have h4 := hN (N + 1) (Nat.le_succ N)
  rw [dist_zero_right, norm_pow] at h4
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero N)).1 h4

theorem map_le_one (f : K →+* L) (h : ∀ y : K, ‖y‖ < 1 → ‖f y‖ < 1) {ϖ : K} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ < 1) {x : K} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ 1 := by
  by_contra hc
  replace hc := not_le.1 hc
  have hfϖ : 0 < ‖f ϖ‖ := norm_pos_iff.2 ((map_ne_zero f).2 hϖ0)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖f ϖ‖) hc
  have h1 : ‖ϖ * x ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖ϖ‖ * ‖x‖ ^ n ≤ ‖ϖ‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hx
      _ < 1 := by rw [mul_one]; exact hϖ
  have h2 := h _ h1
  rw [map_mul, map_pow, norm_mul, norm_pow] at h2
  rw [div_lt_iff₀ hfϖ] at hn
  linarith [mul_comm (‖f x‖ ^ n) ‖f ϖ‖]

theorem map_norm_one (f : K →+* L) (h : ∀ y : K, ‖y‖ < 1 → ‖f y‖ < 1) {ϖ : K} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ < 1) {x : K} (hx : ‖x‖ = 1) : ‖f x‖ = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have a := map_le_one f h hϖ0 hϖ hx.le
  have b := map_le_one f h hϖ0 hϖ (x := x⁻¹) (by rw [norm_inv, hx, inv_one])
  rw [map_inv₀, norm_inv] at b
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 ((map_ne_zero f).2 hx0)
  have := (inv_le_one₀ hpos).1 b
  linarith

theorem exists_rpow (f : K →+* L) (h : ∀ y : K, ‖y‖ < 1 → ‖f y‖ < 1) {ϖ : K} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ < 1) (hd : ∀ a : K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ‖ϖ‖ ^ k) :
    ∃ β : ℝ, 0 < β ∧ ∀ a : K, ‖f a‖ ^ β = ‖a‖ := by
  have hρ0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hϖ0
  have hσ0 : 0 < ‖f ϖ‖ := norm_pos_iff.2 ((map_ne_zero f).2 hϖ0)
  have hσ1 : ‖f ϖ‖ < 1 := h _ hϖ
  have hβ : 0 < Real.log ‖ϖ‖ / Real.log ‖f ϖ‖ :=
    div_pos_of_neg_of_neg (Real.log_neg hρ0 hϖ) (Real.log_neg hσ0 hσ1)
  refine ⟨_, hβ, fun a => ?_⟩
  have key : ‖f ϖ‖ ^ (Real.log ‖ϖ‖ / Real.log ‖f ϖ‖) = ‖ϖ‖ := by
    rw [Real.rpow_def_of_pos hσ0, mul_div_cancel₀ _ (Real.log_neg hσ0 hσ1).ne, Real.exp_log hρ0]
  by_cases ha : a = 0
  · subst ha
    simp [Real.zero_rpow hβ.ne']
  obtain ⟨k, hk⟩ := hd a ha
  have hu : ‖a * ϖ ^ (-k)‖ = 1 := by
    rw [norm_mul, norm_zpow, hk, ← zpow_add₀ hρ0.ne', add_neg_cancel, zpow_zero]
  have hfu := map_norm_one f h hϖ0 hϖ hu
  rw [map_mul, map_zpow₀, norm_mul, norm_zpow] at hfu
  have hfa : ‖f a‖ = ‖f ϖ‖ ^ k := by
    rw [eq_inv_of_mul_eq_one_left hfu, zpow_neg, inv_inv]
  rw [hfa, hk, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hσ0.le, mul_comm (k : ℝ),
    Real.rpow_mul hσ0.le, key]
end gen

theorem unif_facts (x : LocalCorrespondence.LF) (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) :
    ‖(ϖ : x.K)‖ < 1 ∧ ∀ a : x.K, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ‖(ϖ : x.K)‖ ^ k := by
  unfold RamanujanSelberg.Unif at h
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Valued.toNormedField.norm_lt_one_iff, h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · have hva : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
    set n := WithZero.log (Valued.v a)
    have hn : Valued.v a = WithZero.exp n := (WithZero.exp_log hva).symm
    have hρ0 : 0 < ‖(ϖ : x.K)‖ := norm_pos_iff.2 ϖ.ne_zero
    have hv1 : Valued.v (a * (ϖ : x.K) ^ n) = 1 := by
      rw [map_mul, map_zpow₀, h, hn, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have hy : ‖a * (ϖ : x.K) ^ n‖ = 1 := le_antisymm
      (Valued.toNormedField.norm_le_one_iff.2 hv1.le) (Valued.toNormedField.one_le_norm_iff.2 hv1.ge)
    rw [norm_mul, norm_zpow] at hy
    refine ⟨-n, ?_⟩
    rw [eq_inv_of_mul_eq_one_left hy, zpow_neg]

end ArtinGaloisProofs.normUnit
