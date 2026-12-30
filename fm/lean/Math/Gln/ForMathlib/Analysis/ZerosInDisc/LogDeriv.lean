import Gln.ForMathlib.Analysis.ZerosInDisc.Factor

open Complex Metric Set MeromorphicOn

namespace Science.ZerosInDisc

theorem exists_zeros_count {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ M / Real.log (R / r) := by
  have hR : 0 < R := by linarith
  set F : ℂ → ℂ := fun z => (f c)⁻¹ * f z with hF
  have hFa : AnalyticOnNhd ℂ F (closedBall c |R|) := by
    rw [abs_of_pos hR]
    exact fun z hz => analyticAt_const.mul (hf z hz)
  have hFc : F c = 1 := by simp [hF, hc]
  have hJ := hFa.sum_divisor_le (r := r) (M := Real.exp M) (by rwa [abs_of_pos hr])
    (by rwa [abs_of_pos hr, abs_of_pos hR]) (Real.one_le_exp hM) (by simp [hFc]) (by
      intro z hz
      rw [abs_of_pos hR] at hz
      have := hb z (sphere_subset_closedBall hz)
      have h0 : 0 < ‖f c‖ := norm_pos_iff.2 hc
      simp only [hF, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ h0, mul_comm]
      exact this)
  rw [hFc, norm_one, div_one, Real.log_exp, abs_of_pos hr] at hJ
  rw [abs_of_pos hR] at hFa
  have hsub : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hrR.le
  have hdiv : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ ∧
      divisor F (closedBall c r) z = (analyticOrderNatAt f z : ℤ) := by
    intro z hz
    have htop : analyticOrderAt f z ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
        (mem_closedBall_self hR.le) (hsub hz)
        (by rw [(hf c (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.2 hc]; simp)
    refine ⟨htop, ?_⟩
    have h1 : analyticOrderAt F z = analyticOrderAt f z := by
      have := analyticOrderAt_mul (f := fun _ => (f c)⁻¹) analyticAt_const (hf z (hsub hz))
      rw [analyticAt_const.analyticOrderAt_eq_zero.2 (inv_ne_zero hc), zero_add] at this
      exact this
    rw [AnalyticOnNhd.divisor_apply (hFa.mono hsub) hz, h1, ← Nat.cast_analyticOrderNatAt htop]
    simp
  have hfin := (divisor F (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ z ∈ closedBall c r ∧ f z = 0 := by
    intro z
    rw [Finite.mem_toFinset]
    constructor
    · intro hz
      have hz' := (divisor F (closedBall c r)).supportWithinDomain hz
      refine ⟨hz', apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
      intro h0
      apply hz
      show divisor F (closedBall c r) z = 0
      rw [(hdiv z hz').2, h0]; simp
    · rintro ⟨hz, h0⟩ h1
      have h2 : divisor F (closedBall c r) z = 0 := h1
      rw [(hdiv z hz).2] at h2
      have h3 := (hf z (hsub hz)).analyticOrderAt_ne_zero.2 h0
      rw [← Nat.cast_analyticOrderNatAt (hdiv z hz).1] at h3
      simp_all
  refine ⟨hfin.toFinset, hmem, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by
    rw [Finite.coe_toFinset])] at hJ
  refine le_trans (le_of_eq ?_) hJ
  push_cast
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [(hdiv ρ ((hmem ρ).1 hρ).1).2]
  simp

private theorem norm_cofactor_le {f g : ℂ → ℂ} {c : ℂ} {b R M : ℝ} (hb : b < 1) (hR : 0 < R)
    (Z : Finset ℂ) (m : ℂ → ℕ) (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (b * R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hfg : ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * g z)
    (hf : ∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) :
    ∀ z ∈ closedBall c R,
      ‖g z‖ ≤ Real.exp (M + (∑ ρ ∈ Z, (m ρ : ℝ)) * Real.log (1 / (1 - b))) * ‖g c‖ := by
  intro z hz
  have h1b : 0 < 1 - b := by linarith
  have hd : DiffContOnCl ℂ g (ball c R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c hR.ne']
    exact hg.differentiableOn
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_
    (by rwa [closure_ball c hR.ne'])
  intro w hw
  rw [frontier_ball c hR.ne'] at hw
  have hw' : ‖w - c‖ = R := by simpa [dist_eq_norm] using hw
  set N : ℕ := ∑ ρ ∈ Z, m ρ with hN
  have hlow : ((1 - b) * R) ^ N ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ m ρ‖ := by
    rw [hN, ← Finset.prod_pow_eq_pow_sum, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    rw [norm_pow]
    have h1 : ‖ρ - c‖ ≤ b * R := by simpa [dist_eq_norm] using hZ ρ hρ
    have h2 := norm_sub_le_norm_sub_add_norm_sub w ρ c
    gcongr
    linarith
  have hup : ‖∏ ρ ∈ Z, (c - ρ) ^ m ρ‖ ≤ R ^ N := by
    rw [hN, ← Finset.prod_pow_eq_pow_sum, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    rw [norm_pow]
    have h1 : ‖c - ρ‖ ≤ b * R := by simpa [dist_eq_norm, norm_sub_rev] using hZ ρ hρ
    gcongr
    nlinarith
  have h3 := hf w (sphere_subset_closedBall hw)
  rw [hfg w, hfg c, norm_mul, norm_mul] at h3
  have h4 : ((1 - b) * R) ^ N * ‖g w‖ ≤ Real.exp M * (R ^ N * ‖g c‖) :=
    calc _ ≤ _ := by gcongr
      _ ≤ _ := h3
      _ ≤ _ := by gcongr
  have h5 : Real.exp (M + (∑ ρ ∈ Z, (m ρ : ℝ)) * Real.log (1 / (1 - b)))
      = Real.exp M * (1 / (1 - b)) ^ N := by
    rw [Real.exp_add, ← Nat.cast_sum, ← hN, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [h5]
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, one_div, inv_pow]
  field_simp

theorem exists_zeros_logDeriv {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → 1 ≤ M →
      AnalyticOnNhd ℂ f (closedBall c R) → f c ≠ 0 →
      (∀ z ∈ closedBall c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) →
      ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ closedBall c (b * R) ∧ f z = 0) ∧
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ C * M ∧
        ∀ s ∈ closedBall c (a * R), f s ≠ 0 →
          ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ C * M / R := by
  have hb0 : 0 < b := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hba : 0 < b - a := by linarith
  have hl1 : 0 < Real.log (1 / b) := Real.log_pos (by rw [lt_div_iff₀ hb0]; linarith)
  have hl2 : 0 < Real.log (1 / (1 - b)) := Real.log_pos (by rw [lt_div_iff₀ h1b]; linarith)
  set C₁ := 1 / Real.log (1 / b) with hC₁
  set C₂ := 1 + C₁ * Real.log (1 / (1 - b)) with hC₂
  set C₃ := 8 * C₂ * b / (b - a) ^ 2 with hC₃
  have p1 : 0 < C₁ := by positivity
  have p2 : 0 < C₂ := by positivity
  have p3 : 0 < C₃ := by positivity
  refine ⟨C₁ + C₃, by positivity, fun f c R M hR hM hf hc hbd => ?_⟩
  have hbR : b * R < R := by nlinarith
  have haR : a * R < b * R := by nlinarith
  obtain ⟨Z, hZ, hN⟩ := exists_zeros_count (r := b * R) (by positivity) hbR (by linarith) hf hc hbd
  have hN' : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ C₁ * M := by
    rw [show R / (b * R) = 1 / b by field_simp] at hN
    rw [hC₁, one_div_mul_eq_div]
    exact hN
  refine ⟨Z, hZ, hN'.trans (by nlinarith), fun s hs hs0 => ?_⟩
  have hsub : closedBall c (b * R) ⊆ closedBall c R := closedBall_subset_closedBall hbR.le
  have hsub' : ball c (b * R) ⊆ closedBall c R := ball_subset_closedBall.trans hsub
  obtain ⟨g, hg, hg0, hfg⟩ := exists_factor hf Z (fun ρ hρ => hsub ((hZ ρ).1 hρ).1) fun ρ hρ =>
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
      (mem_closedBall_self hR.le) (hsub ((hZ ρ).1 hρ).1)
      (by rw [(hf c (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.2 hc]; simp)
  have hgne : ∀ z ∈ ball c (b * R), g z ≠ 0 := fun z hz h0 =>
    hg0 z ((hZ z).2 ⟨ball_subset_closedBall hz, by rw [hfg, h0, mul_zero]⟩) h0
  have hgb := norm_cofactor_le hb hR Z _ (fun ρ hρ => ((hZ ρ).1 hρ).1) hg hfg hbd
  have hmain := norm_logDeriv_le_of_ne_zero (K := C₂ * M) (by positivity) haR (by positivity)
    (hg.mono hsub') hgne (fun z hz => (hgb z (hsub' hz)).trans (by
      gcongr
      rw [hC₂]
      nlinarith [mul_le_mul_of_nonneg_right hN' hl2.le])) hs
  rw [logDeriv_factor Z _ hfg
    (hg s (closedBall_subset_closedBall (by linarith) hs)).differentiableAt hs0,
    add_sub_cancel_left]
  refine hmain.trans ?_
  have : 8 * (C₂ * M) * (b * R) / (b * R - a * R) ^ 2 = C₃ * M / R := by
    rw [hC₃, ← sub_mul]; field_simp
  rw [this]
  gcongr
  linarith

end Science.ZerosInDisc
