import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.LastIndex

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

def tg (n : ℕ) (hl : 0 < l) (hn : l ≤ n) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (x y ξ : Fin l → ℝ) : ℂ :=
  F ξ * exp (-(2 * Real.pi * I * (ξ ⬝ᵥ y : ℝ))) * Ψ (col l x * (gc n hl hn ξ)⁻¹)

variable {hl : 0 < l} {hn : l ≤ n} {F : (Fin l → ℝ) → ℂ} {Ψ : GL (Fin n) ℝ → ℂ}

theorem continuous_tg (hF : Continuous F) (hΨ : Continuous Ψ) :
    Continuous fun p : (Fin l → ℝ) × (Fin l → ℝ) × (Fin l → ℝ) => tg n hl hn F Ψ p.1 p.2.1 p.2.2 := by
  unfold tg
  refine ((hF.comp (by fun_prop)).mul ?_).mul (hΨ.comp ?_)
  · refine Complex.continuous_exp.comp (Continuous.neg (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
    unfold dotProduct
    exact continuous_finset_sum _ fun i _ => by fun_prop
  · exact ((cont_col l).comp continuous_fst).mul ((gc_cont hl hn).comp (by fun_prop)).inv

theorem tg_eq_zero_of_eq_zero {ξ : Fin l → ℝ} (h : F ξ = 0) (x y) : tg n hl hn F Ψ x y ξ = 0 := by
  unfold tg; rw [h, zero_mul, zero_mul]

def ce (l : ℕ) : Fin l → ℝ := fun a => if a.val + 1 = l then 1 else 0

theorem tg_eq_zero_of_notMem_closedBall (hF : Bump l F) {ξ : Fin l → ℝ} (h : ξ ∉ Metric.closedBall (ce l) (1 / 2)) (x y) : tg n hl hn F Ψ x y ξ = 0 := by
  refine tg_eq_zero_of_eq_zero ?_ x y
  by_contra h0
  exact h (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hF.2 ξ h0)

theorem integrable_tg (hF : Bump l F) (hΨ : Continuous Ψ) (x y) : Integrable (tg n hl hn F Ψ x y) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_tg (hl := hl) (hn := hn) hF.1.continuous hΨ).comp (by fun_prop : Continuous fun ξ : Fin l → ℝ => (x, y, ξ))
  · exact HasCompactSupport.intro (isCompact_closedBall (ce l) (1 / 2)) fun ξ h => tg_eq_zero_of_notMem_closedBall hF h x y

theorem inn_one_eq_integral_tg (hF : Bump l F) (x y) : inn l F Ψ x y 1 = ∫ ξ, tg n hl hn F Ψ x y ξ := by
  unfold inn tg
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases h : F ξ = 0
  · simp only [h, zero_mul]
  · simp only [mul_one, gc_eq hl hn hF h]

theorem bump_mul (hF : Bump l F) {c : (Fin l → ℝ) → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) : Bump l fun ξ => c ξ * F ξ :=
  ⟨hc.mul hF.1, fun ξ h => hF.2 ξ (right_ne_zero_of_mul h)⟩

theorem coord_smooth (b : Fin l) : ContDiff ℝ (⊤ : ℕ∞) fun ξ : Fin l → ℝ => ((ξ b : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ b)

theorem bump_div (hl : 0 < l) (hF : Bump l F) : Bump l fun ξ => ((ξ (la hl) : ℝ) : ℂ)⁻¹ * F ξ := by
  refine ⟨contDiff_iff_contDiffAt.2 fun ξ => ?_, fun ξ h => hF.2 ξ (right_ne_zero_of_mul h)⟩
  by_cases h : ξ (la hl) = 0
  · have ho : IsOpen {η : Fin l → ℝ | η (la hl) < 1 / 2} := isOpen_lt (continuous_apply _) continuous_const
    have hz : (fun η => ((η (la hl) : ℝ) : ℂ)⁻¹ * F η) =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [ho.mem_nhds (show ξ (la hl) < 1 / 2 by rw [h]; norm_num)] with η hη
      have : F η = 0 := by
        by_contra h0
        have e := cl_eq hl hF h0
        have : cl hl η (la hl) = max (η (la hl)) (1 / 2) := by unfold cl; rw [Function.update_self]
        rw [e] at this
        have h2 : (1 / 2 : ℝ) ≤ η (la hl) := by rw [this]; exact le_max_right _ _
        exact absurd hη (not_lt.2 h2)
      rw [this, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact ((coord_smooth (la hl)).contDiffAt.inv (by exact_mod_cast h)).mul hF.1.contDiffAt

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
