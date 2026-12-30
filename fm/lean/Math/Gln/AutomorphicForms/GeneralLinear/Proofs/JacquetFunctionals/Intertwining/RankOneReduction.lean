import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningRankOneReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem main : ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ExistsSimpleRootTestFunction := by
  intro _ 𝕜 _ _ _ μ hμ
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : ∀ r : ℝ, f r ≠ 0 → 1 / 2 < r ∧ r < 3 / 2 := by
    intro r hr
    have : r ∈ Function.support f := hr
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have h1 : f.rOut = 1 / 2 := rfl
    rw [h1] at this
    constructor <;> linarith [this.1, this.2]
  set g : 𝕜 → ℝ := fun t => f ‖t‖ / (max ‖t‖ (1 / 4)) ^ dd 𝕜 with hg
  have hgc : Continuous g := by
    refine (f.continuous.comp continuous_norm).div ((continuous_norm.max continuous_const).pow _) fun t => ?_
    have : (0 : ℝ) < max ‖t‖ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (pow_pos this _).ne'
  have hg0 : ∀ t, 0 ≤ g t := fun t => div_nonneg f.nonneg (pow_nonneg (le_trans (by norm_num) (le_max_right _ _)) _)
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝕜) 2) fun t ht => ?_
    have h2 : ¬ ‖t‖ ≤ 2 := fun h => ht (by simpa using h)
    have : f ‖t‖ = 0 := by
      by_contra hne
      have := (hsupp _ hne).2
      linarith [not_le.mp h2]
    simp only [hg, this, zero_div]
  have hg1 : g 1 ≠ 0 := by
    have h1 : f ‖(1 : 𝕜)‖ = 1 := by
      rw [norm_one]
      exact f.one_of_mem_closedBall (by simp [f])
    simp only [hg, h1]
    have : (0 : ℝ) < max ‖(1 : 𝕜)‖ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (div_pos one_pos (pow_pos this _)).ne'
  have hJ : 0 < ∫ t, g t ∂μ := hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero hgs hg0 hg1
  set J := ∫ t, g t ∂μ with hJdef
  refine ⟨fun r => f r / J, f.contDiff.div_const J, fun r hr => ?_, ?_⟩
  · have : f r ≠ 0 := fun h => hr (by show f r / J = 0; rw [h, zero_div])
    obtain ⟨a, b⟩ := hsupp r this
    exact ⟨a.le, by linarith⟩
  · unfold UnitsIntegral
    have e : ∀ t : 𝕜, (if h : t = 0 then (0 : ℂ) else ((f ‖(Units.mk0 t h).val‖ / J : ℝ) : ℂ)) / (md t : ℂ) = ((g t / J : ℝ) : ℂ) := by
      intro t
      by_cases ht : t = 0
      · subst ht
        have : f ‖(0 : 𝕜)‖ = 0 := by
          by_contra hne
          have := (hsupp _ hne).1
          rw [norm_zero] at this
          linarith
        rw [dif_pos rfl, zero_div]
        simp only [hg, this, zero_div, Complex.ofReal_zero]
      · rw [dif_neg ht]
        simp only [Units.val_mk0, hg, md]
        by_cases hf : f ‖t‖ = 0
        · simp [hf]
        · have h1 := (hsupp _ hf).1
          have : max ‖t‖ (1 / 4) = ‖t‖ := max_eq_left (by linarith)
          rw [this]
          push_cast
          ring
    simp only [e]
    rw [integral_complex_ofReal, integral_div, ← hJdef, div_self hJ.ne']
    simp

end GeneralLinearForms.Proofs₂.IntertwiningRankOneReduction
