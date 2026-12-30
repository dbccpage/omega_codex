import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralEntireContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem boundedInStrips_div_gaussian (hplg : PhragmenLindelofGaussianGrowth) (E₀ : ℂ → ℂ) (hE₀ : IsEntireBoundedInStrips E₀) (q c : ℂ) (m : ℕ) (hq : q ≠ 0) (hc : c ≠ 0) (σ : ℝ)
    (hb : ∀ a b : ℝ, σ < a → ∃ C, ∀ s : ℂ, (a ≤ s.re → s.re ≤ b → ‖E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ m)‖ ≤ C) ∧ (a ≤ -s.re → -s.re ≤ b → ‖E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ m)‖ ≤ C)) :
    IsEntireBoundedInStrips fun s => E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ m) := by
  have hγ : ∀ s : ℂ, q * (c * exp (s ^ 2 / 4)) ^ m ≠ 0 := fun s => mul_ne_zero hq (pow_ne_zero _ (mul_ne_zero hc (exp_ne_zero _)))
  have hd : Differentiable ℂ fun s => E₀ s / (q * (c * exp (s ^ 2 / 4)) ^ m) := by
    refine hE₀.1.div ?_ hγ
    fun_prop
  refine ⟨hd, fun a b => ?_⟩
  set B : ℝ := max (max |a| |b|) |σ| + 1 with hB
  have hBσ : σ < B := by rw [hB]; linarith [le_abs_self σ, le_max_right (max |a| |b|) |σ|]
  have hBa : -B ≤ a := by rw [hB]; linarith [neg_abs_le a, le_max_left |a| |b|, le_max_left (max |a| |b|) |σ|]
  have hBb : b ≤ B := by rw [hB]; linarith [le_abs_self b, le_max_right |a| |b|, le_max_left (max |a| |b|) |σ|]
  have hB0 : 0 < B := by rw [hB]; linarith [abs_nonneg σ, le_max_right (max |a| |b|) |σ|]
  obtain ⟨M, hM⟩ := hb B B hBσ
  obtain ⟨C₀, hC₀⟩ := hE₀.2 (-B) B
  refine ⟨M, fun s hs1 hs2 => ?_⟩
  refine hplg _ (-B) B M (|C₀| * (‖q‖ * ‖c‖ ^ m)⁻¹) ((m : ℝ) / 4) hd (by linarith) (fun z hz1 hz2 => ?_) (fun z hz => ?_) s (by linarith) (by linarith)
  · rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_exp, mul_pow, div_eq_mul_inv]
    have h1 : ‖E₀ z‖ ≤ |C₀| := le_trans (hC₀ z hz1 hz2) (le_abs_self _)
    have h2 : (z ^ 2 / 4).re = (z.re ^ 2 - z.im ^ 2) / 4 := by
      have : z ^ 2 / 4 = z ^ 2 * ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_mul_ofReal, sq, Complex.mul_re]; ring
    have h3 : (Real.exp (z ^ 2 / 4).re ^ m)⁻¹ ≤ Real.exp ((m : ℝ) / 4 * z.im ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, h2]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (m : ℝ) * z.re ^ 2 := by positivity
      nlinarith
    have hp : 0 < ‖q‖ * ‖c‖ ^ m := by positivity
    rw [← mul_assoc, mul_inv]
    calc ‖E₀ z‖ * ((‖q‖ * ‖c‖ ^ m)⁻¹ * (Real.exp (z ^ 2 / 4).re ^ m)⁻¹) ≤ |C₀| * ((‖q‖ * ‖c‖ ^ m)⁻¹ * Real.exp ((m : ℝ) / 4 * z.im ^ 2)) := by gcongr
      _ = _ := by ring
  · rcases hz with hz | hz
    · exact (hM z).2 (by rw [hz]; linarith) (by rw [hz]; linarith)
    · exact (hM z).1 (by rw [hz]) (by rw [hz])

end GeneralLinearForms.Proofs₂.ZetaIntegralEntireContinuation
