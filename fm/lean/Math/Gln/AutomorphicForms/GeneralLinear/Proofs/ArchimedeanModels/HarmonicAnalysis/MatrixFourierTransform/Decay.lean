import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.OscillatingDerivatives

open Filter Complex MeasureTheory Set
open scoped Topology ContDiff Nat FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.TracePairingFourierBound

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma int_bd (ν : Measure V) [ν.IsAddHaarMeasure] (K : Set V) (hK : IsCompact K) (g : V → ℝ) (M : ℝ)
    (h0 : ∀ y ∉ K, g y = 0) (hM : ∀ y, |g y| ≤ M) : ∫ y, g y ∂ν ≤ M * (ν K).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) h0]
  have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := K) (f := g) (C := M) hK.measure_lt_top (fun y _ => hM y)
  exact (le_abs_self _).trans (by simpa [Measure.real] using this)

lemma one_add_pow (a : ℝ) (ha : 0 ≤ a) (N : ℕ) : (1 + a) ^ N ≤ 2 ^ N * (1 + a ^ N) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + a ^ N) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha N])
  · calc (1 + a) ^ N ≤ (2 * a) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * a ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + a ^ N) := by gcongr; linarith

theorem decay (ν : Measure V) [ν.IsAddHaarMeasure] (L : V →L[ℝ] V →L[ℝ] ℝ)
    (hL : ∀ w : V, ∃ v : V, ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ |L v w|) (K : Set V) (hK : IsCompact K) (N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : V → ℂ) (M : ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ K → (∀ p ≤ N, ∀ y, ‖iteratedFDeriv ℝ p f y‖ ≤ M) →
      ∀ w, ‖VectorFourier.fourierIntegral 𝐞 ν L.toLinearMap₁₂ f w‖ * (1 + ‖w‖) ^ N ≤ c * M := by
  refine ⟨2 ^ N * (1 + 2 ^ N * (N + 1)) * (ν K).toReal, by positivity, fun f M hf hs hM w => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hcs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  have hint : ∀ (k n : ℕ), (k : ℕ∞) ≤ 0 → (n : ℕ∞) ≤ ⊤ → Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) ν := by
    intro k n _ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    · exact ((hcs.iteratedFDeriv (𝕜 := ℝ) n).norm).mul_left
  have hS : ∀ n ≤ N, ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ∂ν
      ≤ (n + 1) * (M * (ν K).toReal) := by
    intro n hn
    calc _ ≤ ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1), M * (ν K).toReal := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_product, Finset.mem_range] at hp
          have p0 : p.1 = 0 := by omega
          refine int_bd ν K hK _ M (fun y hy => ?_) (fun y => ?_)
          · have : iteratedFDeriv ℝ p.2 f y = 0 := by
              by_contra hne
              exact hy (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) p.2 (Function.mem_support.2 hne)))
            simp [this]
          · rw [p0, pow_zero, one_mul, abs_norm]; exact hM _ (by omega) y
      _ = _ := by simp
  have key := fun (n : ℕ) (v : V) => VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (μ := ν) (K := 0) (N := ⊤) (k := 0) (n := n) L
    (by exact_mod_cast hf) hint le_rfl le_top v w
  simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add] at key
  set F := ‖VectorFourier.fourierIntegral 𝐞 ν L.toLinearMap₁₂ f w‖ with hF
  set m := M * (ν K).toReal with hm
  have hm0 : 0 ≤ m := by positivity
  have k0 : F ≤ m := by
    have := (key 0 0).trans (mul_le_mul_of_nonneg_left (hS 0 (Nat.zero_le _)) (by positivity))
    simpa using this
  have kN : ‖w‖ ^ N * F ≤ 2 ^ N * (N + 1) * m := by
    obtain ⟨v, hv, hvw⟩ := hL w
    have h1 := (key N v).trans (mul_le_mul_of_nonneg_left (hS N le_rfl) (by positivity))
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simpa using k0
      · rw [← h0, zero_pow hN.ne', zero_mul]; positivity
    have h2 : (‖w‖ ^ 2) ^ N * F ≤ ‖w‖ ^ N * 2 ^ N * ((N + 1) * m) := by
      calc (‖w‖ ^ 2) ^ N * F ≤ |L v w| ^ N * F := by gcongr
        _ ≤ ‖v‖ ^ N * 2 ^ N * ((N + 1) * m) := h1
        _ ≤ _ := by gcongr
    have h3 : ‖w‖ ^ N * (‖w‖ ^ N * F) ≤ ‖w‖ ^ N * (2 ^ N * (N + 1) * m) := by
      calc _ = (‖w‖ ^ 2) ^ N * F := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  calc F * (1 + ‖w‖) ^ N ≤ F * (2 ^ N * (1 + ‖w‖ ^ N)) := by
        have := one_add_pow ‖w‖ (norm_nonneg w) N
        gcongr
    _ = 2 ^ N * (F + ‖w‖ ^ N * F) := by ring
    _ ≤ 2 ^ N * (m + 2 ^ N * (N + 1) * m) := by gcongr
    _ = _ := by rw [hm]; ring

end GeneralLinearForms.Proofs₂.TracePairingFourierBound
