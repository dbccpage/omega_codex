import Mathlib
open Complex Filter Topology
noncomputable section
namespace TotallyRealModularity.ArchimedeanFactorCancellation
theorem ev_ne {b : ℂ → ℂ} (hb : Differentiable ℂ b) (h0 : b ≠ 0) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, b s ≠ 0 := by
  rcases (hb.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (funext fun s => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun x _ => hb.analyticAt x) isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ s)) h0
  · exact h
theorem eq_of_ev {Φ : ℂ → ℂ} {z : ℂ} (hc : ContinuousAt Φ z) (h : ∀ᶠ s in 𝓝[≠] z, Φ s = 0) : Φ z = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ hs => hs.symm))
theorem ev_ne_half (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, s ≠ 1 / 2 := by
  by_cases hz : z = 1 / 2
  · subst hz; exact eventually_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (eventually_ne_nhds hz)
theorem gc_diff {s : ℂ} (hs : -1 / 2 < s.re) : DifferentiableAt ℂ (fun t : ℂ => Gammaℂ (t + 1 / 2)) s := by
  have h1 : DifferentiableAt ℂ Gamma (s + 1 / 2) := differentiableAt_Gamma _ fun m e => by
    have := congrArg Complex.re e
    simp at this
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  simp only [Gammaℂ_def]
  exact ((differentiableAt_const _).mul ((differentiableAt_id.add_const _).neg.const_cpow
    (Or.inl (by simp [Real.pi_ne_zero])))).mul (h1.comp s (differentiableAt_id.add_const _))
theorem gc_ne {s : ℂ} (hs : -1 / 2 < s.re) : Gammaℂ (s + 1 / 2) ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by simp; linarith))
  rw [Ne, cpow_eq_zero_iff]
  simp [Real.pi_ne_zero]
theorem gammaReal_inv_mul_eq_gammaComplex_inv (p : ℕ) (hp : p < 2) : ∃ (h : ℂ → ℂ) (σ : ℂ), σ ^ 2 = 1 ∧ (∀ s, h (1 - s) = σ * h s) ∧
    ∀ s, s ≠ 1 / 2 → h s ≠ 0 ∧
      (Gammaℝ (s + 1 / 2 + p))⁻¹ * (Gammaℝ (s - 1 / 2 + p))⁻¹ = h s * (Gammaℂ (s + 1 / 2))⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  interval_cases p
  · refine ⟨fun s => (s - 1 / 2) / (2 * Real.pi), -1, by norm_num, fun s => by ring, fun s hs => ⟨?_, ?_⟩⟩
    · exact div_ne_zero (sub_ne_zero.2 hs) (mul_ne_zero two_ne_zero hpi)
    · have e := Gammaℝ_add_two (s := s - 1 / 2) (sub_ne_zero.2 hs)
      have hy : (s - 1 / 2) / (2 * Real.pi) * ((s - 1 / 2) / (2 * Real.pi))⁻¹ = 1 :=
        mul_inv_cancel₀ (div_ne_zero (sub_ne_zero.2 hs) (mul_ne_zero two_ne_zero hpi))
      rw [← Gammaℝ_mul_Gammaℝ_add_one, show s + 1 / 2 + 1 = s - 1 / 2 + 2 by ring, e,
        show Gammaℝ (s - 1 / 2) * (s - 1 / 2) / 2 / Real.pi = Gammaℝ (s - 1 / 2) * ((s - 1 / 2) / (2 * Real.pi)) by ring]
      simp only [Nat.cast_zero, add_zero, mul_inv]
      linear_combination (-((Gammaℝ (s + 1 / 2))⁻¹ * (Gammaℝ (s - 1 / 2))⁻¹)) * hy
  · refine ⟨fun _ => 1, 1, by norm_num, fun s => by ring, fun s _ => ⟨one_ne_zero, ?_⟩⟩
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    simp only [Nat.cast_one, one_mul, mul_inv, show s - 1 / 2 + 1 = s + 1 / 2 by ring]
    ring
theorem core {F a b E H : ℂ → ℂ} {c σ C : ℂ} {A : ℝ} {d : ℕ} (hA : 0 < A) (hF : Differentiable ℂ F)
    (hb : Differentiable ℂ b) (hb0 : b ≠ 0) (hE : ∀ s, E s = C * (A : ℂ) ^ (-s)) (hσ : σ ^ 2 = 1)
    (hH : ∀ s, H (1 - s) = σ * H s) (hH0 : ∀ s, s ≠ 1 / 2 → H s ≠ 0)
    (hFE : ∀ s, F s * b s = a s * E s * F (1 - s))
    (hGJ : ∀ s, s ≠ 1 / 2 → a s * (H (1 - s) * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ d) =
      c * b s * (H s * (Gammaℂ (s + 1 / 2))⁻¹ ^ d)) :
    ∃ (Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ d * F s) ∧ ∀ s, Λ (1 - s) = w * Λ s := by
  set L0 : ℂ → ℂ := fun s => (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ d * F s with hL0
  have A0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have dL : ∀ s : ℂ, -1 / 2 < s.re → DifferentiableAt ℂ L0 s := fun s hs =>
    (((differentiableAt_id.div_const 2).const_cpow (Or.inl A0)).mul ((gc_diff hs).pow d)).mul (hF s)
  have dL' : ∀ s : ℂ, s.re < 3 / 2 → DifferentiableAt ℂ (fun t => L0 (1 - t)) s := fun s hs =>
    (dL (1 - s) (by simp; linarith)).comp s ((differentiableAt_const 1).sub differentiableAt_id)
  set κ : ℂ := σ * c * C * (A : ℂ) ^ (-(1 / 2 : ℂ)) with hκ
  have key : ∀ s : ℂ, -1 / 2 < s.re → s.re < 3 / 2 → s ≠ 1 / 2 → b s ≠ 0 → L0 s = κ * L0 (1 - s) := by
    intro s h1 h2 h3 h4
    have g1 := pow_ne_zero d (gc_ne h1)
    have g2 := pow_ne_zero d (gc_ne (s := 1 - s) (by simp; linarith))
    have e := hGJ s h3
    rw [hH, inv_pow, inv_pow] at e
    have hH1 := hH0 s h3
    have k1 : a s * σ * Gammaℂ (s + 1 / 2) ^ d = c * b s * Gammaℂ (1 - s + 1 / 2) ^ d := by
      have i1 := mul_inv_cancel₀ g1
      have i2 := mul_inv_cancel₀ g2
      have i3 := mul_inv_cancel₀ hH1
      linear_combination (Gammaℂ (s + 1 / 2) ^ d * Gammaℂ (1 - s + 1 / 2) ^ d * (H s)⁻¹) * e
        - (a s * σ * Gammaℂ (s + 1 / 2) ^ d) * i3 - (a s * σ * Gammaℂ (s + 1 / 2) ^ d * (H s * (H s)⁻¹)) * i2
        + (c * b s * Gammaℂ (1 - s + 1 / 2) ^ d) * i3
        + (c * b s * Gammaℂ (1 - s + 1 / 2) ^ d * (H s * (H s)⁻¹)) * i1
    have k2 : σ * Gammaℂ (s + 1 / 2) ^ d * F s = c * Gammaℂ (1 - s + 1 / 2) ^ d * E s * F (1 - s) := by
      apply mul_left_cancel₀ h4
      linear_combination σ * Gammaℂ (s + 1 / 2) ^ d * hFE s + E s * F (1 - s) * k1
    rw [hE] at k2
    have p1 : (A : ℂ) ^ (-s) * (A : ℂ) ^ (s / 2) = (A : ℂ) ^ (-(1 / 2 : ℂ)) * (A : ℂ) ^ ((1 - s) / 2) := by
      rw [← cpow_add _ _ A0, ← cpow_add _ _ A0]; ring_nf
    simp only [hL0, hκ]
    linear_combination (-(Gammaℂ (s + 1 / 2) ^ d * F s * (A : ℂ) ^ (s / 2))) * hσ
      + (σ * (A : ℂ) ^ (s / 2)) * k2 + (σ * c * C * Gammaℂ (1 - s + 1 / 2) ^ d * F (1 - s)) * p1
  have strip : ∀ z : ℂ, -1 / 2 < z.re → z.re < 3 / 2 → L0 z = κ * L0 (1 - z) := by
    intro z h1 h2
    have U : IsOpen {s : ℂ | -1 / 2 < s.re ∧ s.re < 3 / 2} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have : (fun s => L0 s - κ * L0 (1 - s)) z = 0 := by
      refine eq_of_ev (Φ := fun s => L0 s - κ * L0 (1 - s)) ((dL z h1).sub ((dL' z h2).const_mul κ)).continuousAt ?_
      filter_upwards [nhdsWithin_le_nhds (U.mem_nhds ⟨h1, h2⟩), ev_ne_half z, ev_ne hb hb0 z] with s hs h3 h4
      simp [key s hs.1 hs.2 h3 h4]
    simpa [sub_eq_zero] using this
  set Λ : ℂ → ℂ := fun s => if -1 / 2 < s.re then L0 s else κ * L0 (1 - s) with hΛ
  have dΛ : Differentiable ℂ Λ := fun s => by
    by_cases hs : -1 / 2 < s.re
    · refine (dL s hs).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with t ht
      simp [hΛ, show -1 / 2 < t.re from ht]
    · refine ((dL' s (by linarith)).const_mul κ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds (show s.re < 1 / 2 by linarith)] with t ht
      have ht' : t.re < 1 / 2 := ht
      by_cases h : -1 / 2 < t.re
      · simp [hΛ, h, strip t h (by linarith)]
      · simp [hΛ, h]
  have hpos : ∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ d * F s := fun s hs => by
    simp [hΛ, show -1 / 2 < s.re by linarith, hL0]
  by_cases hk : κ ^ 2 = 1
  · refine ⟨Λ, κ, dΛ, ?_, hpos, fun s => ?_⟩
    · have : (κ - 1) * (κ + 1) = 0 := by linear_combination hk
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · by_cases h1 : -1 / 2 < s.re
      · by_cases h2 : -1 / 2 < (1 - s).re
        · have := strip s h1 (by simp at h2; linarith)
          simp only [hΛ, if_pos h1, if_pos h2]
          linear_combination (-κ) * this + (-(L0 (1 - s))) * hk
        · simp only [hΛ, if_pos h1, if_neg h2, sub_sub_cancel]
      · have h2 : -1 / 2 < (1 - s).re := by simp; linarith
        simp only [hΛ, if_neg h1, if_pos h2]
        linear_combination (-(L0 (1 - s))) * hk
  · have z0 : ∀ z : ℂ, -1 / 2 < z.re → z.re < 3 / 2 → L0 z = 0 := fun z h1 h2 => by
      have e1 := strip z h1 h2
      have e2 := strip (1 - z) (by simp; linarith) (by simp; linarith)
      rw [sub_sub_cancel] at e2
      have : (κ ^ 2 - 1) * L0 z = 0 := by linear_combination (-1 : ℂ) * e1 - κ * e2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hk)
    have ev : Λ =ᶠ[𝓝 (1 / 2 : ℂ)] 0 := by
      have U : IsOpen {s : ℂ | -1 / 2 < s.re ∧ s.re < 3 / 2} :=
        (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
      filter_upwards [U.mem_nhds (show (1 / 2 : ℂ) ∈ _ by constructor <;> norm_num)] with t ht
      simp [hΛ, ht.1, z0 t ht.1 ht.2]
    have all := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x _ => dΛ.analyticAt x)
      isPreconnected_univ (Set.mem_univ _) ev
    refine ⟨Λ, 1, dΛ, Or.inl rfl, hpos, fun s => ?_⟩
    rw [all (Set.mem_univ (1 - s)), all (Set.mem_univ s)]; simp
end TotallyRealModularity.ArchimedeanFactorCancellation
