import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.RelativeInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ} {H : Type} [Group H]

def ZetaIntegrand (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) (g : H) (x : Mx n K) : ℂ :=
  (if h : IsUnit (of x) then Φ (g * j h.unit) else 0) * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

theorem localGodementJacquetZeta_eq_integral_zetaIntegrand (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) (g : H) :
    LocalGodementJacquetZeta μ j Ψ Φ s g = ∫ x, ZetaIntegrand j Ψ Φ s g x ∂muM μ n n := rfl

theorem measurable_exp_mul_log_norm_det (s : ℂ) : Measurable fun x : Mx n K => exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖) := by
  have h1 : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det (A := fun x : Mx n K => of x) continuous_id
  have h2 : Measurable fun x : Mx n K => Real.log ‖(of x).det‖ := Real.measurable_log.comp h1.norm.measurable
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h2).const_mul _)

theorem exists_integrable_zetaIntegrand (hzi : ZetaIntegrandIntegrable) (hL : Lc μ Kp Ts) : ∃ σ₀ : ℝ, ∀ (j : GL (Fin n) K →* H) (Φ : H → ℂ) (C : ℝ) (g : H),
    (Continuous fun x => Φ (g * j x)) → (∀ h, ‖Φ h‖ ≤ C) → ∀ Ψ ∈ Ts n, ∀ s : ℂ, σ₀ < s.re →
      Integrable (ZetaIntegrand j Ψ Φ s g) (muM μ n n) := by
  obtain ⟨hm, σ₀, h⟩ := hzi K μ Kp Ts hL n 0
  refine ⟨σ₀ + (n + 1) / 2, fun j Φ C g hc hb Ψ hΨ s hs => ?_⟩
  have hd := hL.dec n Ψ hΨ
  have hD := h (s.re - (n + 1) / 2) (by linarith) Ψ hd.1.measurable hd.2.1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 1)
  refine Integrable.mono' (hD.norm.const_mul C) ?_ (Eventually.of_forall fun x => ?_)
  · exact (((hm _ hc).mul hd.1.measurable).mul (measurable_exp_mul_log_norm_det s)).aestronglyMeasurable
  · have e1 : ‖exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)‖ = Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) := by
      rw [Complex.norm_exp]
      congr 1
      simp
    unfold ZetaIntegrand ex0
    by_cases hx : IsUnit (of x)
    · rw [dif_pos hx, dif_pos hx, norm_mul, norm_mul, norm_mul, norm_mul, e1]
      simp only [pow_zero, norm_one, one_mul]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    · rw [dif_neg hx]
      simp only [zero_mul, norm_zero]
      positivity

theorem localGodementJacquetZeta_sum_testFunction (j : GL (Fin n) K →* H) (Φ : H → ℂ) (s : ℂ) (g : H) (N : ℕ) (c : Fin N → ℂ) (Ψ : Fin N → Mx n K → ℂ)
    (hi : ∀ r, Integrable (ZetaIntegrand j (Ψ r) Φ s g) (muM μ n n)) :
    LocalGodementJacquetZeta μ j (fun x => ∑ r, c r * Ψ r x) Φ s g = ∑ r, c r * LocalGodementJacquetZeta μ j (Ψ r) Φ s g := by
  simp only [localGodementJacquetZeta_eq_integral_zetaIntegrand]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun r _ => (hi r).const_mul (c r)]
  congr 1
  funext x
  unfold ZetaIntegrand
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem localGodementJacquetZeta_zero₂ (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (s : ℂ) : LocalGodementJacquetZeta μ j Ψ (0 : H → ℂ) s = 0 := by
  funext g
  simp [LocalGodementJacquetZeta]

theorem map_one_of (hlin : St_lin) (hL : Lc μ Kp Ts) (κ : GL (Fin n) K) (hκ : ‖κ.val.det‖ = 1) :
    (muM μ n n).map (fun x => of.symm (κ.val * of x)) = muM μ n n := by
  rw [((hlin K μ Kp Ts hL).2 n n).2.2.1 κ, hκ]
  simp
end

end GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
