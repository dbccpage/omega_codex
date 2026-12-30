import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.FourierDecay

open Filter Complex MeasureTheory Set
open scoped Classical ENNReal Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateZetaIntegralBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜]

lemma iLb (𝕜 : Type) [RCLike 𝕜] (R : ℝ) : ∃ C : ℝ, ∀ x : CharacterEntry, |(x.1 : ℝ)| ≤ R → ‖x.2‖ ≤ R → ‖iL 𝕜 x‖ ≤ C := by
  have h : ∀ w : ℕ, ∃ C : ℝ, ∀ s ∈ Metric.closedBall (0 : ℂ) R,
      ‖(if dd 𝕜 = 1 then (Gammaℝ (s + w))⁻¹ else (Gammaℂ (s + (w : ℂ) / 2))⁻¹)‖ ≤ C := by
    intro w
    refine (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (Continuous.continuousOn ?_)
    split_ifs
    · exact differentiable_Gammaℝ_inv.continuous.comp (continuous_id.add continuous_const)
    · exact differentiable_Gammaℂ_inv.continuous.comp (continuous_id.add continuous_const)
  choose C hC using h
  refine ⟨∑ w ∈ Finset.range (⌈R⌉₊ + 2), |C w|, fun x h1 h2 => ?_⟩
  have hw : wt 𝕜 x.1 ∈ Finset.range (⌈R⌉₊ + 2) := by
    rw [Finset.mem_range]
    have a1 : (x.1 % 2).toNat ≤ 1 := by omega
    have a2 : x.1.natAbs ≤ ⌈R⌉₊ := by
      have : ((x.1.natAbs : ℕ) : ℝ) ≤ (⌈R⌉₊ : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact h1.trans (Nat.le_ceil R)
      exact_mod_cast this
    unfold wt; split_ifs <;> omega
  refine le_trans ?_ (Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) hw)
  exact (hC (wt 𝕜 x.1) x.2 (by simpa using h2)).trans (le_abs_self _)

lemma norm_iR_eq_norm_iL (x : CharacterEntry) : ‖iR 𝕜 x‖ = ‖iL 𝕜 (-x.1, 1 - x.2)‖ := by
  unfold iR; rw [norm_mul, norm_zpow, norm_I, one_zpow, one_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def gg (t : 𝕜) : ℝ := if md t ≤ 1 then 1 * md t ^ (-(1 / 2) : ℝ) else 1 * md t ^ (-2 : ℝ)

lemma zetaMajorant_nonneg (t : 𝕜) : 0 ≤ gg t := by
  have : 0 ≤ md t := pow_nonneg (norm_nonneg _) _
  unfold gg; split_ifs <;> positivity

lemma norm_tate_integral_le (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (S : ℝ) (m : ℕ) (hm : S + 1 ≤ m) (φ : 𝕜 → ℂ) (A : ℝ) (h1 : ∀ t, ‖φ t‖ ≤ A)
    (h2 : ∀ t, md t ^ m * ‖φ t‖ ≤ A) (x : CharacterEntry) (hx : 1 / 2 ≤ x.2.re) (hx' : x.2.re ≤ S) : ‖Z1 μ φ x‖ ≤ A * ∫ t, gg t ∂μ := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 0)
  have hi : Integrable (gg : 𝕜 → ℝ) μ := maj μ 1 (-(1 / 2)) (-2) 1 1 one_pos (by norm_num) (by norm_num)
  rw [zetaIntegral_eq_integral_additiveKernel, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul A) (Eventually.of_forall fun t => ?_)
  by_cases ht : t = 0
  · subst ht; rw [Kf_zero]; simpa using mul_nonneg hA (zetaMajorant_nonneg _)
  have hp := modulus_unit_pos ht
  rw [norm_mul, Kf_norm x ht]
  unfold gg
  split_ifs with hc
  · rw [one_mul]
    exact mul_le_mul (h1 t) (Real.rpow_le_rpow_of_exponent_ge hp hc (by linarith)) (by positivity) hA
  · rw [one_mul]
    have e : md t ^ (x.2.re - 1) = md t ^ m * md t ^ (x.2.re - 1 - m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]; congr 1; ring
    rw [e, ← mul_assoc, mul_comm ‖φ t‖]
    exact mul_le_mul (h2 t) (Real.rpow_le_rpow_of_exponent_le (not_le.1 hc).le (by linarith)) (by positivity) hA

theorem main : ArchimedeanWhittakerIntegrals.St_f1 → ArchimedeanWhittakerIntegrals.St_z1 → ArchimedeanWhittakerIntegrals.St_t1 → TateZetaBumpBound := by
  intro _ _ t1 𝕜 _ _ _ μ R hSD
  have := hSD.1
  obtain ⟨C3, hC3⟩ := iLb 𝕜 (R + 1)
  set m : ℕ := ⌈R + 2⌉₊ with hm
  have hmR : (R + 1) + 1 ≤ (m : ℝ) := by have := Nat.le_ceil (R + 2); linarith
  set K : ℕ := dd 𝕜 * m with hK
  set V : ℝ := μ.real (Metric.closedBall (0 : 𝕜) 2)
  set I0 : ℝ := ∫ t : 𝕜, gg t ∂μ
  have hV : 0 ≤ V := measureReal_nonneg
  have hI0 : 0 ≤ I0 := integral_nonneg zetaMajorant_nonneg
  refine ⟨K, |C3| * ((2 ^ K + 2 ^ K * (K + 1) * V) * I0), fun ψ χ B hψ h2 hB hR1 hR2 => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hmd : ∀ t : 𝕜, md t ^ m = ‖t‖ ^ K := fun t => by unfold md; rw [← pow_mul]
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  set A : ℝ := (2 ^ K + 2 ^ K * (K + 1) * V) * B with hAdef
  have hre : |χ.2.re| ≤ R := (abs_re_le_norm _).trans hR2
  have hre' := abs_le.1 hre
  have fin : ∀ (c Z : ℂ), ‖c‖ ≤ C3 → ‖Z‖ ≤ A * I0 → ‖c * Z‖ ≤ |C3| * ((2 ^ K + 2 ^ K * (K + 1) * V) * I0) * B := by
    intro c Z hc hZ
    rw [norm_mul]
    calc ‖c‖ * ‖Z‖ ≤ |C3| * (A * I0) := mul_le_mul (hc.trans (le_abs_self _)) hZ (norm_nonneg _) (abs_nonneg _)
      _ = _ := by rw [hAdef]; ring
  by_cases hs : 1 / 2 ≤ χ.2.re
  · have e : NormalizedTateIntegral μ ψ χ = iL 𝕜 χ * Z1 μ ψ χ := by unfold NormalizedTateIntegral; rw [if_pos (by linarith)]
    rw [e]
    refine fin _ _ (hC3 χ (by linarith) (by linarith)) (norm_tate_integral_le μ (R + 1) m hmR ψ A ?_ ?_ χ hs (by linarith))
    · intro t
      have := hB 0 (Nat.zero_le _) t
      rw [norm_iteratedFDeriv_zero] at this
      calc ‖ψ t‖ ≤ 1 * B := by linarith
        _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by
          gcongr
          have : 0 ≤ 2 ^ K * ((K : ℝ) + 1) * V := by positivity
          linarith
    · intro t
      rw [hmd]
      by_cases ht : 2 < ‖t‖
      · rw [h2 t ht]; simp only [norm_zero, mul_zero]; positivity
      · have := hB 0 (Nat.zero_le _) t
        rw [norm_iteratedFDeriv_zero] at this
        calc ‖t‖ ^ K * ‖ψ t‖ ≤ 2 ^ K * B := by gcongr; exact not_lt.1 ht
          _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by
            gcongr
            have : 0 ≤ 2 ^ K * ((K : ℝ) + 1) * V := by positivity
            linarith
  · have e : NormalizedTateIntegral μ ψ χ = iR 𝕜 χ * Z1 μ (F1 μ ψ) (-χ.1, 1 - χ.2) := by
      unfold NormalizedTateIntegral
      split_ifs with h0
      · obtain ⟨Φ, hΦ⟩ := exists_schwartzMap_eq_of_bump hψ
        have := t1 𝕜 μ hSD Φ χ h0 (by linarith)
        rw [hΦ] at this
        rw [mul_comm, this, mul_comm]
      · rfl
    rw [e]
    have hn : ‖(1 : ℂ) - χ.2‖ ≤ R + 1 := by
      calc ‖(1 : ℂ) - χ.2‖ ≤ ‖(1 : ℂ)‖ + ‖χ.2‖ := norm_sub_le _ _
        _ ≤ R + 1 := by rw [norm_one]; linarith
    refine fin _ _ ?_ (norm_tate_integral_le μ (R + 1) m hmR (F1 μ ψ) A ?_ ?_ (-χ.1, 1 - χ.2) ?_ ?_)
    · rw [norm_iR_eq_norm_iL]
      exact hC3 _ (by simp only [Int.cast_neg, abs_neg]; linarith) hn
    · intro t
      have := dec μ 0 ψ B hψ h2 (fun j hj => hB j (hj.trans (Nat.zero_le _))) t
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at this
      calc ‖F1 μ ψ t‖ ≤ V * B := this
        _ ≤ (2 ^ K + 2 ^ K * (K + 1) * V) * B := by
          gcongr
          have : 1 * 1 * V ≤ 2 ^ K * ((K : ℝ) + 1) * V := by
            gcongr
            have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
            linarith
          linarith
    · intro t
      rw [hmd]
      refine (dec μ K ψ B hψ h2 hB t).trans ?_
      rw [hAdef, add_mul]
      have : 0 ≤ (2 : ℝ) ^ K * B := by positivity
      linarith
    · simp only [sub_re, one_re]; linarith
    · simp only [sub_re, one_re]; linarith

end GeneralLinearForms.Proofs₂.TateZetaIntegralBound
