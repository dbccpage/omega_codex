import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.HaarToTorus
set_option autoImplicit false
open MeasureTheory Real Matrix ArtinGalois.AW
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem volume_torusTracePowRealPart_smallBall_le (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (φ r δ : ℝ) (hδ : 0 < δ) :
    volume ({θ : Fin k → ℝ | |torusTracePowRealPart φ m θ - r| ≤ δ} ∩ unitBox₂ k) ≤ ENNReal.ofReal (12 * Real.sqrt (Real.sqrt δ)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  exact volume_torusTracePowRealPart_smallBall_le_add_two k' m hm φ r δ hδ

theorem volume_symplecticTorus_smallBall_le (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (r δ : ℝ) (hδ : 0 ≤ δ) :
    volume ({θ : Fin k → ℝ | |fSp m θ - r| ≤ δ} ∩ unitBox₂ k) ≤ ENNReal.ofReal (6 * Real.sqrt (δ / 2)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact volume_symplecticTorus_smallBall_le_succ k' m hm r δ hδ

set_option maxHeartbeats 800000 in
theorem haarSmall : HaarSmall := by
  intro hWU hWS n sp m hn hm μ hprob hinv η hη
  haveI := hprob
  haveI := hinv
  by_cases hsp : sp
  · set K : ℝ := ((2 * n + 1).factorial : ℝ) with hK
    have hK0 : 0 < K := by positivity
    set ε := η / (2 * K) with hε
    have hε0 : 0 < ε := by positivity
    set δ₀ : ℝ := (η / (24 * K)) ^ 4 / 2 with hδ₀
    have hδ₀0 : 0 < δ₀ := by positivity
    refine ⟨δ₀, hδ₀0, fun α β w hab _ => ?_⟩
    obtain ⟨κ, hκ1, -, r, hred⟩ := reduce_proj α β w hab
    refine (measure_mono (fun g hg => hred _ _ hg)).trans ?_
    have hb := haar_le_torus μ m κ hκ1.le r δ₀ ε hδ₀0 hε0 K hK0 ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd
      (fun x => ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd x)) K hK0.le (fun θ => norm_altA_zero_le_factorial θ)
      (torusTracePowRealPart (Complex.arg κ) m) (continuous_torusTracePowRealPart _ _) (fun θ => by rw [trace_pow_diagonal_snocInvProd n sp hsp m θ]; exact re_mul_sum_pow_eq_torusTracePowRealPart m κ hκ1 θ)
      (fun F hF => by rw [hWU n sp hsp μ inferInstance inferInstance F hF, hK]; push_cast; rfl)
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hv := volume_torusTracePowRealPart_smallBall_le (2 * n) m (by omega) hm (Complex.arg κ) r (2 * δ₀) (by positivity)
    have hv' := ENNReal.toReal_le_of_le_ofReal (by positivity) hv
    have hsq : Real.sqrt (Real.sqrt (2 * δ₀)) = η / (24 * K) := by
      rw [hδ₀, show 2 * ((η / (24 * K)) ^ 4 / 2) = ((η / (24 * K)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq] at hv'
    calc K ^ 2 / K * ((volume ({θ | |torusTracePowRealPart (Complex.arg κ) m θ - r| ≤ 2 * δ₀} ∩ unitBox₂ (2 * n))).toReal + ε)
        ≤ K ^ 2 / K * (12 * (η / (24 * K)) + ε) := by gcongr
      _ = η := by rw [hε]; field_simp; ring
  · set K : ℝ := (n.factorial : ℝ) * 2 ^ n with hK
    have hK0 : 0 < K := by positivity
    set c : ℝ := ((2 ^ n * n.factorial : ℕ) : ℝ) with hc
    have hc0 : 0 < c := by positivity
    set ε := η / (2 * (K ^ 2 / c)) with hε
    have hKc : 0 < K ^ 2 / c := by positivity
    have hε0 : 0 < ε := by positivity
    set δ₀ : ℝ := (η / (12 * (K ^ 2 / c))) ^ 2 with hδ₀
    have hδ₀0 : 0 < δ₀ := by positivity
    refine ⟨δ₀, hδ₀0, fun α β w hab hβ => ?_⟩
    obtain ⟨κ, hκ1, hκβ, r, hred⟩ := reduce_proj α β w hab
    have hκ : κ = 1 := hκβ (hβ hsp)
    refine (measure_mono (fun g hg => hred _ _ hg)).trans ?_
    have hb := haar_le_torus μ m κ hκ1.le r δ₀ ε hδ₀0 hε0 c hc0 ArtinGalois.BaseChangeLemmaOfInputs.tSp
      (fun x => ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x) K hK0.le (fun θ => norm_altC_zero_le_factorial_mul_two_pow θ)
      (fSp m) (fSp_cont m) (fun θ => by rw [hκ, one_mul, trace_pow_diagonal_symplecticTorus n sp hsp m θ]; exact fSp_eq m θ)
      (fun F hF => by rw [hWS n sp hsp μ inferInstance inferInstance F hF, hc]; push_cast; rfl)
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hv := volume_symplecticTorus_smallBall_le n m hn hm r (2 * δ₀) (by positivity)
    have hv' := ENNReal.toReal_le_of_le_ofReal (by positivity) hv
    have hsq : Real.sqrt (2 * δ₀ / 2) = η / (12 * (K ^ 2 / c)) := by
      rw [show 2 * δ₀ / 2 = δ₀ by ring, hδ₀, Real.sqrt_sq (by positivity)]
    rw [hsq] at hv'
    calc K ^ 2 / c * ((volume ({θ | |fSp m θ - r| ≤ 2 * δ₀} ∩ unitBox₂ n)).toReal + ε)
        ≤ K ^ 2 / c * (6 * (η / (12 * (K ^ 2 / c))) + ε) := by gcongr
      _ = η := by rw [hε]; field_simp; ring

end ArtinGaloisProofs.TraceWeightEstimate
