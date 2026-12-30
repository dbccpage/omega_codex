import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Filter Real
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero

theorem ev_L (B₀ ε θ : ℝ) (hε : 0 < ε) (hB : 0 ≤ B₀) (hθ : 0 < θ) :
    ∀ᶠ L : ℝ in atTop, 24 ≤ L ∧ 2 / L ^ 2 < θ ∧
      B₀ + Real.log 4 + 3 * Real.log L + ε / 4 * L + 24 * (B₀ + 5 * Real.log L + ε / 2 * L + 1) / L ≤ ε * L := by
  have hlo := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < ε / 24 by positivity)
  have hθ' : Tendsto (fun L : ℝ => 2 / L ^ 2) atTop (nhds 0) := by
    have := (tendsto_pow_atTop (two_ne_zero)).inv_tendsto_atTop.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using this
  have hev3 := hθ'.eventually (gt_mem_nhds hθ)
  filter_upwards [hlo, hev3, eventually_ge_atTop (24 : ℝ),
    eventually_ge_atTop ((2 * B₀ + 4 + 17 * ε) * 8 / (5 * ε))] with L h1 h3 h24 norms_le_uniformBound
  refine ⟨h24, h3, ?_⟩
  have hL : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog : Real.log L ≤ ε / 24 * L := by
    simpa [abs_of_nonneg hlogL, abs_of_pos hL] using h1
  have hlog4 : Real.log 4 < 3 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num) (by norm_num)
    linarith
  have hdiv : 24 * (B₀ + 5 * Real.log L + ε / 2 * L + 1) / L ≤ B₀ + 1 + 17 * ε := by
    rw [div_le_iff₀ hL]
    nlinarith
  have hbig' : 2 * B₀ + 4 + 17 * ε ≤ 5 * ε / 8 * L := by
    rw [div_le_iff₀ (by positivity)] at norms_le_uniformBound
    nlinarith
  nlinarith

theorem ev_T (B₀ ε θ : ℝ) (hε : 0 < ε) (hB : 0 ≤ B₀) (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop, 2 ≤ T ∧ 24 ≤ Real.log T ∧ 2 / Real.log T ^ 2 < θ ∧
      B₀ + Real.log 4 + 3 * Real.log (Real.log T) + ε / 4 * Real.log T +
        24 * (B₀ + 5 * Real.log (Real.log T) + ε / 2 * Real.log T + 1) / Real.log T ≤ ε * Real.log T := by
  filter_upwards [Real.tendsto_log_atTop.eventually (ev_L B₀ ε θ hε hB hθ), eventually_ge_atTop (2 : ℝ)]
    with T h h2
  exact ⟨h2, h⟩

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
