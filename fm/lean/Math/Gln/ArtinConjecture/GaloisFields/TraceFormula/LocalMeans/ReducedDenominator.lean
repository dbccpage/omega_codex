import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.RationalAgreement
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7

theorem differentiable_natCast_cpow_neg (q : ℕ) (hq : 1 < q) : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ (-s) := by
  intro s
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  exact (differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow (Or.inl h0)

theorem eqOn_G {q : ℕ} (hq : 1 < q) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (C : ℝ) (hC : ∀ s : ℂ, s.re < C → s ∈ U) (ha hb : Polynomial ℂ) (C' : ℝ)
    (hrel : ∀ s : ℂ, s.re < C' → G s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) :
    ∀ s ∈ U, G s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s)) := by
  set F : ℂ → ℂ := fun s => G s * hb.eval ((q : ℂ) ^ (-s)) - ha.eval ((q : ℂ) ^ (-s)) with hF
  have hd : DifferentiableOn ℂ F U := by
    have h1 : Differentiable ℂ fun s : ℂ => hb.eval ((q : ℂ) ^ (-s)) :=
      (Polynomial.differentiable hb).comp (differentiable_natCast_cpow_neg q hq)
    have h2 : Differentiable ℂ fun s : ℂ => ha.eval ((q : ℂ) ^ (-s)) :=
      (Polynomial.differentiable ha).comp (differentiable_natCast_cpow_neg q hq)
    exact (hG.mul h1.differentiableOn).sub h2.differentiableOn
  have han := hd.analyticOnNhd hU
  set z₀ : ℂ := ((min C C' - 1 : ℝ) : ℂ)
  have hz₀ : z₀.re < min C C' := by
    show (((min C C' - 1 : ℝ) : ℂ)).re < min C C'
    rw [Complex.ofReal_re]; linarith
  have hz₀U : z₀ ∈ U := hC z₀ (lt_of_lt_of_le hz₀ (min_le_left _ _))
  have hev : F =ᶠ[𝓝 z₀] 0 := by
    have ho : IsOpen {s : ℂ | s.re < min C C'} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [ho.mem_nhds hz₀] with s hs
    simp only [hF, Pi.zero_apply]
    rw [hrel s (lt_of_lt_of_le hs (min_le_right _ _)), sub_self]
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hev
  intro s hs
  have h := this hs
  simp only [hF, Pi.zero_apply] at h
  exact sub_eq_zero.mp h

theorem eventually_natCast_cpow_neg_ne {q : ℕ} (hq : 1 < q) (M : ℝ) :
    ∀ᶠ s in 𝓝[≠] (M : ℂ), (q : ℂ) ^ (-s) ≠ (q : ℂ) ^ (-(M : ℂ)) := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hlog : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity)]
  have hball : Metric.ball (M : ℂ) (2 * Real.pi / Real.log q) ∈ 𝓝 (M : ℂ) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with s hs hne
  intro heq
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0] at heq
  have h1 : Complex.exp (Complex.log q * (-s) - Complex.log q * (-(M : ℂ))) = 1 := by
    rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  rw [hlog] at hm
  have hdist : ‖s - (M : ℂ)‖ < 2 * Real.pi / Real.log q := by rwa [Metric.mem_ball, dist_eq_norm] at hs
  have hnorm : ‖(Real.log q : ℂ) * (-s) - (Real.log q : ℂ) * (-(M : ℂ))‖ = Real.log q * ‖s - (M : ℂ)‖ := by
    rw [show (Real.log q : ℂ) * (-s) - (Real.log q : ℂ) * (-(M : ℂ)) = -((Real.log q : ℂ) * (s - M)) by ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlq]
  have hlt : ‖(Real.log q : ℂ) * (-s) - (Real.log q : ℂ) * (-(M : ℂ))‖ < 2 * Real.pi := by
    rw [hnorm]
    calc Real.log q * ‖s - (M : ℂ)‖ < Real.log q * (2 * Real.pi / Real.log q) := by gcongr
      _ = 2 * Real.pi := by field_simp
  rw [hm] at hlt
  have hm0 : m = 0 := by
    by_contra hm0
    have : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      exact_mod_cast this
    have hn : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hn] at hlt
    nlinarith [Real.pi_pos]
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  have : (Real.log q : ℂ) * (s - M) = 0 := by linear_combination -hm
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (Complex.ofReal_eq_zero.mp h) hlq.ne'
  · exact hne (sub_eq_zero.mp h)

end ArtinGaloisProofs.a12_l7n_norm7

namespace ArtinGaloisProofs.a12_l7n_norm7
open Filter Topology Polynomial

theorem tendsto_eval_natCast_cpow_neg (q : ℕ) (hq : 1 < q) (M : ℝ) (P : Polynomial ℂ) :
    Tendsto (fun s : ℂ => P.eval ((q : ℂ) ^ (-s))) (𝓝[≠] (M : ℂ)) (𝓝 (P.eval ((q : ℂ) ^ (-(M : ℂ))))) :=
  (((Polynomial.differentiable P).comp (differentiable_natCast_cpow_neg q hq)).continuous.tendsto _).mono_left nhdsWithin_le_nhds

theorem tendsto_cpow_neg_sub_pow (q : ℕ) (hq : 1 < q) (M : ℝ) (j : ℕ) :
    Tendsto (fun s : ℂ => ((q : ℂ) ^ (-s) - (q : ℂ) ^ (-(M : ℂ))) ^ j) (𝓝[≠] (M : ℂ))
      (𝓝 (((q : ℂ) ^ (-(M : ℂ)) - (q : ℂ) ^ (-(M : ℂ))) ^ j)) := by
  have := tendsto_eval_natCast_cpow_neg q hq M ((X - C ((q : ℂ) ^ (-(M : ℂ)))) ^ j)
  simpa using this

theorem reduce {q : ℕ} (hq : 1 < q) (M : ℝ) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hM : (M : ℂ) ∈ U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (C1 : ℝ) (hC : ∀ s : ℂ, s.re < C1 → s ∈ U)
    (ha hb : Polynomial ℂ) (hb0 : hb ≠ 0) (C' : ℝ)
    (hrel : ∀ s : ℂ, s.re < C' → G s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) :
    ∃ a₀ b₀ : Polynomial ℂ, b₀ ≠ 0 ∧ b₀.eval ((q : ℂ) ^ (-(M : ℂ))) ≠ 0 ∧
      a₀.eval ((q : ℂ) ^ (-(M : ℂ))) = G M * b₀.eval ((q : ℂ) ^ (-(M : ℂ))) ∧
      ∃ C'' : ℝ, ∀ s : ℂ, s.re < C'' → G s * b₀.eval ((q : ℂ) ^ (-s)) = a₀.eval ((q : ℂ) ^ (-s)) := by
  set X0 : ℂ := (q : ℂ) ^ (-(M : ℂ)) with hX0
  have hall := eqOn_G hq hU hUc hG C1 hC ha hb C' hrel
  have hGc : ContinuousAt G (M : ℂ) := (hG.differentiableAt (hU.mem_nhds hM)).continuousAt
  have hGt : Tendsto G (𝓝[≠] (M : ℂ)) (𝓝 (G M)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
  have hUev : ∀ᶠ s in 𝓝[≠] (M : ℂ), s ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hM)
  set k := hb.rootMultiplicity X0
  set b₀ := hb /ₘ (X - C X0) ^ k
  have hb₀ : (X - C X0) ^ k * b₀ = hb := pow_mul_divByMonic_rootMultiplicity_eq hb X0
  have hb₀X : b₀.eval X0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero X0 hb0
  have hb₀0 : b₀ ≠ 0 := fun h => hb₀X (by rw [h, eval_zero])
  have hdvd : (X - C X0) ^ k ∣ ha := by
    by_cases ha0 : ha = 0
    · rw [ha0]; exact dvd_zero _
    rw [← le_rootMultiplicity_iff ha0]
    by_contra hlt
    rw [not_le] at hlt
    set j := ha.rootMultiplicity X0
    set a₁ := ha /ₘ (X - C X0) ^ j
    have ha₁ : (X - C X0) ^ j * a₁ = ha := pow_mul_divByMonic_rootMultiplicity_eq ha X0
    have ha₁X : a₁.eval X0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero X0 ha0
    have hev : ∀ᶠ s in 𝓝[≠] (M : ℂ), a₁.eval ((q : ℂ) ^ (-s)) =
        G s * (((q : ℂ) ^ (-s) - X0) ^ (k - j) * b₀.eval ((q : ℂ) ^ (-s))) := by
      filter_upwards [hUev, eventually_natCast_cpow_neg_ne hq M] with s hs hne
      have h := hall s hs
      rw [← hb₀, ← ha₁] at h
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
      have hne' : ((q : ℂ) ^ (-s) - X0) ^ j ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
      have hk : k = j + (k - j) := by omega
      rw [hk, pow_add] at h
      apply mul_left_cancel₀ hne'
      linear_combination -h
    have hlim : Tendsto (fun s : ℂ => G s * (((q : ℂ) ^ (-s) - X0) ^ (k - j) * b₀.eval ((q : ℂ) ^ (-s))))
        (𝓝[≠] (M : ℂ)) (𝓝 (G M * ((X0 - X0) ^ (k - j) * b₀.eval X0))) :=
      hGt.mul ((tendsto_cpow_neg_sub_pow q hq M (k - j)).mul (tendsto_eval_natCast_cpow_neg q hq M b₀))
    have hlim2 := (tendsto_eval_natCast_cpow_neg q hq M a₁).congr' hev
    have := tendsto_nhds_unique hlim2 hlim
    rw [sub_self, zero_pow (by omega), zero_mul, mul_zero] at this
    exact ha₁X this
  obtain ⟨a₀, ha₀⟩ := hdvd
  have hcancel : ∀ s ∈ U, (q : ℂ) ^ (-s) ≠ X0 → G s * b₀.eval ((q : ℂ) ^ (-s)) = a₀.eval ((q : ℂ) ^ (-s)) := by
    intro s hs hne
    have h := hall s hs
    rw [← hb₀, ha₀] at h
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    have hne' : ((q : ℂ) ^ (-s) - X0) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    apply mul_left_cancel₀ hne'
    linear_combination h
  refine ⟨a₀, b₀, hb₀0, hb₀X, ?_, ?_⟩
  · have hev : ∀ᶠ s in 𝓝[≠] (M : ℂ), a₀.eval ((q : ℂ) ^ (-s)) = G s * b₀.eval ((q : ℂ) ^ (-s)) := by
      filter_upwards [hUev, eventually_natCast_cpow_neg_ne hq M] with s hs hne
      exact (hcancel s hs hne).symm
    exact tendsto_nhds_unique ((tendsto_eval_natCast_cpow_neg q hq M a₀).congr' hev) (hGt.mul (tendsto_eval_natCast_cpow_neg q hq M b₀))
  · refine ⟨min C1 M, fun s hs => hcancel s (hC s (lt_of_lt_of_le hs (min_le_left _ _))) ?_⟩
    intro heq
    have hsM : s.re < M := lt_of_lt_of_le hs (min_le_right _ _)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hn : ‖(q : ℂ) ^ (-s)‖ = ‖X0‖ := by rw [heq]
    rw [hX0, show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hq0,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hn
    simp only [Complex.neg_re, Complex.ofReal_re] at hn
    have : (q : ℝ) ^ (-M) < (q : ℝ) ^ (-s.re) := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq) (by linarith)
    linarith
end ArtinGaloisProofs.a12_l7n_norm7
