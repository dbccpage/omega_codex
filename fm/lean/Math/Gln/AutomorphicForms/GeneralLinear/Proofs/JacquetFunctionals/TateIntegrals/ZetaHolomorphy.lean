import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.FourierTransformHolomorphic

open Filter Complex MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateZetaIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.TateConditionalConvergence GeneralLinearForms.Proofs₂.TateZetaIntegralBound GeneralLinearForms.Proofs₂.TateZetaPartsHolomorphy

theorem main : St_hint → ArchimedeanWhittakerIntegrals.St_f1 → ArchimedeanWhittakerIntegrals.St_z1 → ArchimedeanWhittakerIntegrals.St_t1 → TateZetaBumpBound → TateZetaBumpEntire := by
  intro hint hf1 _ ht1 _ 𝕜 _ _ _ μ hSD ψ i z a hψ hd hbd s₀
  haveI := hSD.1
  set w : ℂ → ℂ := fun s => z + s * a with hw
  have hwd : Differentiable ℂ w := (differentiable_const z).add (differentiable_id.mul (differentiable_const a))
  set σ₀ := (w s₀).re with hσ₀
  set S : ℝ := |σ₀| + 2 with hS
  set m : ℕ := ⌈S + 1⌉₊ with hm
  have hmS : S + 1 ≤ (m : ℝ) := Nat.le_ceil _
  set K : ℕ := dd 𝕜 * m with hK
  obtain ⟨B, hB⟩ := hbd K s₀
  have hcw : ∀ᶠ s in 𝓝 s₀, |(w s).re - σ₀| < 1 / 4 := by
    have hc : Continuous fun s => |(w s).re - σ₀| := ((Complex.continuous_re.comp hwd.continuous).sub continuous_const).abs
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    simp [hσ₀]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hB.and hcw)
  set V : ℝ := μ.real (Metric.closedBall (0 : 𝕜) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((hball s₀ (Metric.mem_ball_self hε)).1 0 (Nat.zero_le _) 0)
  have hmd : ∀ t : 𝕜, md t ^ m = ‖t‖ ^ K := fun t => by unfold md; rw [← pow_mul]
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  set A : ℝ := (2 ^ K + 2 ^ K * (K + 1) * V) * B with hAdef
  have hKV : 0 ≤ 2 ^ K * ((K : ℝ) + 1) * V := by positivity
  have hψb : ∀ s ∈ Metric.ball s₀ ε, ∀ t, ‖ψ s t‖ ≤ B := fun s hs t => by
    have := (hball s hs).1 0 (Nat.zero_le _) t
    rwa [norm_iteratedFDeriv_zero] at this
  have hσ := abs_nonneg σ₀
  have hle := le_abs_self σ₀
  have hge := neg_abs_le σ₀
  by_cases hc : 1 / 2 ≤ σ₀
  · have h1 : DifferentiableAt ℂ (fun s => Z1 μ (ψ s) (i, w s)) s₀ := by
      refine differentiableAt_tate_integral_family hint μ ψ i w hwd s₀ ε hε A S m hmS (fun s hs t => ?_) (fun s hs t => ?_) (fun s hs => ?_) (fun t => (hd t).differentiableOn) (fun s _ => (hψ s).1.1.continuous.aestronglyMeasurable)
      · calc ‖ψ s t‖ ≤ 1 * B := by linarith [hψb s hs t]
          _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by gcongr; linarith
      · rw [hmd]
        by_cases ht : 2 < ‖t‖
        · rw [(hψ s).2 t ht]; simp only [norm_zero, mul_zero]; positivity
        · calc ‖t‖ ^ K * ‖ψ s t‖ ≤ 2 ^ K * B := by gcongr; exacts [not_lt.1 ht, hψb s hs t]
            _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by gcongr; linarith
      · have := abs_lt.mp (hball s hs).2
        constructor <;> linarith [this.1, this.2]
    refine (((differentiable_iL_comp 𝕜 i w hwd) s₀).mul h1).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have := abs_lt.mp (hball s hs).2
    have hpos : 0 < ((i, z + s * a) : CharacterEntry).2.re := by
      show 0 < (w s).re
      linarith [this.1]
    unfold NormalizedTateIntegral
    rw [if_pos hpos]
    rfl
  · have hc' : σ₀ < 1 / 2 := not_le.mp hc
    have hF : ∀ s, ∃ Θ : 𝓢(𝕜, ℂ), ∀ y, Θ y = F1 μ (ψ s) y := fun s => by
      obtain ⟨Θ, hΘ, -⟩ := hf1 𝕜 μ hSD ((hψ s).1.2.toSchwartzMap (hψ s).1.1)
      exact ⟨Θ, hΘ⟩
    have h1 : DifferentiableAt ℂ (fun s => Z1 μ (F1 μ (ψ s)) (-i, 1 - w s)) s₀ := by
      refine differentiableAt_tate_integral_family hint μ (fun s => F1 μ (ψ s)) (-i) (fun s => 1 - w s) ((differentiable_const _).sub hwd) s₀ ε hε A S m hmS (fun s hs t => ?_) (fun s hs t => ?_) (fun s hs => ?_)
        (fun t => F1H hint μ ψ s₀ ε B (fun s => (hψ s).1.1.continuous) (fun s => (hψ s).2) hd hψb t) (fun s _ => ?_)
      · have := dec μ 0 (ψ s) B (hψ s).1 (hψ s).2 (fun j hj t => (hball s hs).1 j (hj.trans (Nat.zero_le _)) t) t
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at this
        calc ‖F1 μ (ψ s) t‖ ≤ V * B := this
          _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by
            gcongr
            have : V ≤ 2 ^ K * ((K : ℝ) + 1) * V := by
              have h3 : (1 : ℝ) ≤ 2 ^ K * ((K : ℝ) + 1) := by
                have : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
                nlinarith
              nlinarith
            linarith
      · rw [hmd]
        have := dec μ K (ψ s) B (hψ s).1 (hψ s).2 (fun j hj t => (hball s hs).1 j hj t) t
        calc ‖t‖ ^ K * ‖F1 μ (ψ s) t‖ ≤ (2 ^ K * (K + 1) * V) * B := this
          _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by gcongr; linarith
      · have := abs_lt.mp (hball s hs).2
        simp only [Complex.sub_re, Complex.one_re]
        constructor <;> linarith [this.1, this.2]
      · obtain ⟨Θ, hΘ⟩ := hF s
        have : F1 μ (ψ s) = ⇑Θ := funext fun y => (hΘ y).symm
        rw [this]; exact Θ.continuous.aestronglyMeasurable
    refine (((differentiable_iR_comp 𝕜 i w hwd) s₀).mul h1).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have hb := abs_lt.mp (hball s hs).2
    unfold NormalizedTateIntegral
    by_cases hpos : 0 < ((i, z + s * a) : CharacterEntry).2.re
    · rw [if_pos hpos]
      have hlt : ((i, z + s * a) : CharacterEntry).2.re < 1 := by
        show (w s).re < 1
        linarith [hb.2]
      have := ht1 𝕜 μ hSD ((hψ s).1.2.toSchwartzMap (hψ s).1.1) (i, z + s * a) hpos hlt
      have e : Z1 μ (ψ s) (i, z + s * a) * iL 𝕜 (i, z + s * a) = Z1 μ (F1 μ (ψ s)) (-i, 1 - (z + s * a)) * iR 𝕜 (i, z + s * a) := this
      rw [mul_comm, e, mul_comm]
      rfl
    · rw [if_neg hpos]
      rfl

end GeneralLinearForms.Proofs₂.TateZetaIntegralHolomorphy
