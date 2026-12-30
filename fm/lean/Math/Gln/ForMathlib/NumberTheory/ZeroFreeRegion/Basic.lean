import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Defs
import Gln.ForMathlib.NumberTheory.ZeroFreeRegion.Zeta

open Complex Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Science.ZeroFreeRegion

variable {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ}

theorem two_le_cond (hQ : 1 ≤ Q) (t : ℝ) : 2 ≤ Q * (|t| + 2) := by
  have := abs_nonneg t
  nlinarith

theorem log_two_le_ell (hQ : 1 ≤ Q) (t : ℝ) : Real.log 2 ≤ ell Q t :=
  Real.log_le_log (by norm_num) (two_le_cond hQ t)

theorem ell_pos (hQ : 1 ≤ Q) (t : ℝ) : 0 < ell Q t :=
  (Real.log_pos (by norm_num)).trans_le (log_two_le_ell hQ t)

theorem half_le_ell (hQ : 1 ≤ Q) (t : ℝ) : 1 / 2 ≤ ell Q t := by
  have := log_two_le_ell hQ t
  have := Real.log_two_gt_d9
  linarith

theorem ell_mono {Q' t t' : ℝ} (hQ : 1 ≤ Q) (hQ' : Q ≤ Q') (ht : |t| ≤ |t'|) :
    ell Q t ≤ ell Q' t' := by
  have := two_le_cond hQ t
  have := abs_nonneg t
  refine Real.log_le_log (by linarith) ?_
  gcongr
  linarith

theorem region_mono {c c' Q Q' : ℝ} (hc : 0 ≤ c') (h : c' ≤ c) (hQ : 1 ≤ Q) (hQ' : Q ≤ Q') :
    region c' Q' ⊆ region c Q := by
  intro s hs
  have h1 := ell_pos hQ s.im
  have h2 := ell_mono hQ hQ' (le_refl |s.im|)
  have : c' / ell Q' s.im ≤ c / ell Q s.im := by
    gcongr
    linarith
  simp only [region, mem_ofPred_eq] at hs ⊢
  linarith

theorem mem_region_of_one_le {c : ℝ} (hc : 0 ≤ c) (hQ : 1 ≤ Q) {s : ℂ} (hs : 1 ≤ s.re) :
    s ∈ region c Q := by
  have h1 := ell_pos hQ s.im
  have : 0 ≤ c / ell Q s.im := by positivity
  simp only [region, mem_ofPred_eq]
  linarith

theorem lt_re_of_mem_region {c : ℝ} (hc0 : 0 ≤ c) (hc : c < (1 - θ) * Real.log 2) (hQ : 1 ≤ Q)
    {s : ℂ} (hs : s ∈ region c Q) : θ < s.re := by
  have h1 := log_two_le_ell hQ s.im
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : c / ell Q s.im ≤ c / Real.log 2 := by gcongr
  have h4 : c / Real.log 2 < 1 - θ := by rwa [div_lt_iff₀ h2]
  simp only [region, mem_ofPred_eq] at hs
  linarith

theorem ZeroFree.mono {c c' Q Q' : ℝ} (h : ZeroFree c Q E) (hc : 0 ≤ c') (hcc : c' ≤ c)
    (hQ : 1 ≤ Q) (hQ' : Q ≤ Q') : ZeroFree c' Q' E :=
  fun s hs => h s (region_mono hc hcc hQ hQ' hs)

theorem ExceptionalZero.mono {c c' Q Q' β : ℝ} (h : ExceptionalZero c Q E β) (hc : 0 ≤ c')
    (hcc : c' ≤ c) (hQ : 1 ≤ Q) (hQ' : Q ≤ Q') :
    ZeroFree c' Q' E ∨ ExceptionalZero c' Q' E β := by
  by_cases hβ : (β : ℂ) ∈ region c' Q'
  · exact Or.inr ⟨hβ, h.zero, h.simple, fun s hs => h.unique s (region_mono hc hcc hQ hQ' hs)⟩
  · refine Or.inl fun s hs h0 => hβ ?_
    rwa [← h.unique s (region_mono hc hcc hQ hQ' hs) h0]

theorem ExceptionalZero.exists_zeroFree {c β : ℝ} (h : ExceptionalZero c Q E β) (hc : 0 < c)
    (hQ : 1 ≤ Q) (hβ : β < 1) : ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ ZeroFree c' Q E := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < (1 - β) * Real.log 2 := mul_pos (by linarith) h2
  have h4 : 0 < min c ((1 - β) * Real.log 2 / 2) := lt_min hc (by linarith)
  refine ⟨_, h4, min_le_left _ _, ?_⟩
  rcases h.mono h4.le (min_le_left _ _) hQ le_rfl with h' | h'
  · exact h'
  · have := lt_re_of_mem_region (θ := β) h4.le
      ((min_le_right _ _).trans_lt (by linarith)) hQ h'.mem
    simp at this

private theorem norm_term_le_vonMangoldt (hb : ∀ n, ‖b n‖ ≤ D * Λ n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term b s n‖ ≤ D * (Λ n / (n : ℝ) ^ s.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with h
  · simp [h]
  · rw [← mul_div_assoc]
    gcongr
    exact hb n

private theorem norm_term_div_log_le (hb : ∀ n, ‖b n‖ ≤ D * Λ n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => b n / (Real.log n : ℂ)) s n‖
      ≤ D * (Λ n / ((n : ℝ) ^ s.re * Real.log n)) := by
  rw [LSeries.norm_term_eq]
  split_ifs with h
  · simp [h]
  · have := Real.log_natCast_nonneg n
    rw [← mul_div_assoc, norm_div, norm_real, Real.norm_of_nonneg this, div_div,
      mul_comm (Real.log n)]
    gcongr
    exact hb n

private theorem nonneg_of_coeff (hb : ∀ n, ‖b n‖ ≤ D * Λ n) : 0 ≤ D := by
  have h := (norm_nonneg _).trans (hb 2)
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] at h
  exact nonneg_of_mul_nonneg_left h (Real.log_pos (by norm_num))

private theorem summable_of_coeff (hb : ∀ n, ‖b n‖ ≤ D * Λ n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable b s :=
  ((summable_vonMangoldt_div hs).mul_left D).of_norm_bounded (norm_term_le_vonMangoldt hb s)

theorem summable_div_log_of_coeff (hb : ∀ n, ‖b n‖ ≤ D * Λ n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => b n / (Real.log n : ℂ)) s :=
  ((summable_vonMangoldt_div_log hs).mul_left D).of_norm_bounded (norm_term_div_log_le hb s)

private theorem abscissa_div_log_le (hb : ∀ n, ‖b n‖ ≤ D * Λ n) :
    LSeries.abscissaOfAbsConv (fun n => b n / (Real.log n : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy =>
    summable_div_log_of_coeff hb (by simpa using hy)

theorem hasDerivAt_LSeries_div_log (hb : ∀ n, ‖b n‖ ≤ D * Λ n) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (fun n => b n / (Real.log n : ℂ))) (-LSeries b s) s := by
  have h := LSeries_hasDerivAt (s := s)
    ((abscissa_div_log_le hb).trans_lt (by exact_mod_cast hs))
  convert h using 2
  refine LSeries_congr (fun {n} hn => ?_) s
  rcases eq_or_ne n 1 with rfl | h1
  · have := hb 1
    simp at this
    simp [LSeries.logMul, this]
  · have : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have h2 : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast this
    simp only [LSeries.logMul]
    rw [← natCast_log]
    field_simp

namespace IsLFunction

theorem mono {θ' A' D' Q' : ℝ} (h : IsLFunction θ A D Q δ E b) (hθ : θ ≤ θ') (hA0 : 0 ≤ A')
    (hA : A ≤ A') (hD : D ≤ D') (hQ : Q ≤ Q') : IsLFunction θ' A' D' Q' δ E b where
  one_le := h.one_le.trans hQ
  delta_le := h.delta_le
  analytic := h.analytic.mono fun _ hs => hθ.trans_lt hs
  growth s h1 h2 := by
    have := two_le_cond h.one_le s.im
    refine (h.growth s (hθ.trans_lt h1) h2).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hA).trans ?_
    gcongr
  coeff n := (h.coeff n).trans
    (mul_le_mul_of_nonneg_right hD ArithmeticFunction.vonMangoldt_nonneg)
  eq_exp := h.eq_exp

theorem coeff_nonneg (h : IsLFunction θ A D Q δ E b) : 0 ≤ D := nonneg_of_coeff h.coeff

theorem summable (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable b s := summable_of_coeff h.coeff hs

theorem ne_zero (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) : E s ≠ 0 := by
  rw [h.eq_exp s hs]
  have : s - 1 ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp at this
    linarith
  exact mul_ne_zero (pow_ne_zero _ this) (exp_ne_zero _)

theorem logDeriv_eq (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) :
    logDeriv E s = δ / (s - 1) - LSeries b s := by
  have h1 : s - 1 ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp at this
    linarith
  have hev : E =ᶠ[𝓝 s] fun s => (s - 1) ^ δ * exp (LSeries (fun n => b n / (Real.log n : ℂ)) s) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact h.eq_exp z hz
  have hd := ((((hasDerivAt_id s).sub_const 1).fun_pow δ).fun_mul
    (hasDerivAt_LSeries_div_log h.coeff hs).cexp).congr_of_eventuallyEq hev
  rw [logDeriv_apply, hd.deriv, h.eq_exp s hs]
  have := exp_ne_zero (LSeries (fun n => b n / (Real.log n : ℂ)) s)
  have := h.delta_le
  interval_cases δ
  · simp
    field_simp
  · simp
    field_simp
    ring

theorem norm_LSeries_le (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries b s‖ ≤ D * (4 + 4 / (s.re - 1)) := by
  refine (tsum_of_norm_bounded ((summable_vonMangoldt_div hs).mul_left D).hasSum
    (norm_term_le_vonMangoldt h.coeff s)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_vonMangoldt_div_le hs) h.coeff_nonneg

theorem norm_LSeries_div_log_le (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => b n / (Real.log n : ℂ)) s‖ ≤ D * Real.log (s.re / (s.re - 1)) := by
  refine (tsum_of_norm_bounded ((summable_vonMangoldt_div_log hs).mul_left D).hasSum
    (norm_term_div_log_le h.coeff s)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_vonMangoldt_div_log_le hs) h.coeff_nonneg

theorem analyticOrderAt_ne_top (h : IsLFunction θ A D Q δ E b) (hθ : θ < 1) {s : ℂ}
    (hs : θ < s.re) : analyticOrderAt E s ≠ ⊤ := by
  intro h0
  rw [analyticOrderAt_eq_top] at h0
  have := h.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt θ).isPreconnected hs h0
  exact h.ne_zero (s := 2) (by simp) (this (by simp; linarith))

theorem conj (h : IsLFunction θ A D Q δ E b) (hθ : θ < 1) (hb : ∀ n, (b n).im = 0) {s : ℂ}
    (hs : θ < s.re) : E (starRingEnd ℂ s) = starRingEnd ℂ (E s) := by
  have ho : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : AnalyticOnNhd ℂ (fun s => starRingEnd ℂ (E (starRingEnd ℂ s))) {s : ℂ | θ < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have := (h.analytic (starRingEnd ℂ z) (by simpa using hz)).differentiableAt
    have h2 := this.conj_conj
    simp only [conj_conj] at h2
    exact h2.differentiableWithinAt
  have h2 : (fun s => starRingEnd ℂ (E (starRingEnd ℂ s))) =ᶠ[𝓝 2] E := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    rw [h.eq_exp z hz, h.eq_exp _ (by simpa using hz)]
    simp only [map_mul, map_pow, map_sub, conj_conj, map_one, ← exp_conj]
    congr 2
    simp only [LSeries]
    rw [Complex.conj_tsum]
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, conj_ofReal, conj_eq_iff_im.2 (hb n)]
      rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_pos.ne)]
      simp
  have := h1.eqOn_of_preconnected_of_eventuallyEq h.analytic
    (convex_halfSpace_re_gt θ).isPreconnected (show θ < (2 : ℂ).re by simp; linarith) h2 hs
  rw [← this]
  simp

end IsLFunction

theorem eq_exp_of_hasDerivAt {L : ℂ → ℂ} (hb : ∀ n, ‖b n‖ ≤ D * Λ n)
    (hL : ∀ s : ℂ, 1 < s.re → HasDerivAt L (-(LSeries b s) * L s) s)
    (hlim : Tendsto (fun σ : ℝ => L σ) atTop (𝓝 1)) {s : ℂ} (hs : 1 < s.re) :
    L s = exp (LSeries (fun n => b n / (Real.log n : ℂ)) s) := by
  set G := LSeries (fun n => b n / (Real.log n : ℂ)) with hG
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hd : ∀ z ∈ {s : ℂ | 1 < s.re}, HasDerivAt (fun z => L z * exp (-G z)) 0 z := by
    intro z hz
    refine ((hL z hz).fun_mul (hasDerivAt_LSeries_div_log hb hz).fun_neg.cexp).congr_deriv ?_
    ring
  have hc : ∀ z ∈ {s : ℂ | 1 < s.re}, L z * exp (-G z) = L s * exp (-G s) := fun z hz =>
    ho.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hz hs
  have h1 : Tendsto (fun σ : ℝ => G σ) atTop (𝓝 0) := by
    simpa [hG] using LSeries.tendsto_atTop ((abscissa_div_log_le hb).trans_lt (EReal.coe_lt_top 1))
  have h2 := hlim.mul h1.neg.cexp
  have h3 : Tendsto (fun σ : ℝ => L σ * exp (-G σ)) atTop (𝓝 (L s * exp (-G s))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with σ hσ
    exact (hc σ (by simpa using hσ)).symm
  have h4 := tendsto_nhds_unique h3 h2
  rw [exp_neg] at h4
  have := exp_ne_zero (G s)
  field_simp at h4
  simpa using h4

end Science.ZeroFreeRegion
