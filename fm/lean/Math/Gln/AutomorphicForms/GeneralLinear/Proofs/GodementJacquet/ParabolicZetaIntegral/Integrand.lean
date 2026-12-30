import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

def zf {n : ℕ} (Φ : GL (Fin n) K → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (x : Mx n K) : ℂ :=
  ex0 Φ x * Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

def IsContinuousModerateGrowth {n : ℕ} (r : ℕ) (B : ℝ) (Φ : GL (Fin n) K → ℂ) : Prop :=
  Continuous Φ ∧ ∀ x C, 1 ≤ C → HasEntriesBoundedBy C x → ‖Φ x‖ ≤ B * C ^ r

theorem localGodementJacquetZeta_eq_integral_zf [MeasurableSpace K] {n : ℕ} {H : Type} [Group H] (μ : Measure K) (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ)
    (Θ : H → ℂ) (s : ℂ) (g : H) : LocalGodementJacquetZeta μ j Ψ Θ s g = ∫ x, zf (fun y => Θ (g * j y)) Ψ s x ∂muM μ n n := rfl

theorem norm_ex (n : ℕ) (s : ℂ) (t : ℝ) :
    ‖exp ((s - (n + 1) / 2) * (Real.log t : ℂ))‖ = Real.exp ((s.re - (n + 1) / 2) * Real.log t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem integral_eq_of_map_eq_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {M : Measure Y} {φ : X → Y}
    (hφ : Measurable φ) {c : ℝ} (hc : 0 < c) (h : m.map φ = ENNReal.ofReal c • M) (F : Y → ℂ)
    (hF : AEStronglyMeasurable F M) : ∫ y, F y ∂M = (c⁻¹ : ℝ) * ∫ x, F (φ x) ∂m := by
  have hF' : AEStronglyMeasurable F (m.map φ) := by rw [h]; exact hF.smul_measure _
  have e := integral_map hφ.aemeasurable hF'
  rw [h, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul] at e
  rw [← e, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

theorem integrable_comp_of_map_eq_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {M : Measure Y} {φ : X → Y}
    (hφ : Measurable φ) {c : ℝ} (h : m.map φ = ENNReal.ofReal c • M) (F : Y → ℂ)
    (hF : Integrable F M) : Integrable (fun x => F (φ x)) m := by
  have hF' : Integrable F (m.map φ) := by rw [h]; exact hF.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hF'.aestronglyMeasurable hφ.aemeasurable).1 hF'

theorem key1 {n : ℕ} (Φ : GL (Fin n) K → ℂ) (r : ℕ) (B : ℝ) (hΦ : IsContinuousModerateGrowth r B Φ) (Ψ : Mx n K → ℂ) (Ψt : Mx n K → ℂ)
    (s : ℂ) (κ : GL (Fin n) K) (hk : HasEntriesBoundedBy 1 κ⁻¹) (hd : ‖κ.val.det‖ = 1) (y : Mx n K)
    (hΨ : ‖Ψ y‖ ≤ ‖Ψt (of.symm (of y * κ.val))‖) :
    ‖zf Φ Ψ s y‖ ≤ |B| * (n + 1 : ℝ) ^ r * ‖ex0 (fun y => (sz y : ℂ) ^ r) (of.symm (of y * κ.val)) *
      Ψt (of.symm (of y * κ.val)) * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of (of.symm (of y * κ.val))).det‖)‖ := by
  have hdet : ‖(of (of.symm (of y * κ.val))).det‖ = ‖(of y).det‖ := by
    rw [Equiv.apply_symm_apply, Matrix.det_mul, norm_mul, hd, mul_one]
  by_cases hy : IsUnit (of y)
  · have hx : IsUnit (of (of.symm (of y * κ.val))) := by
      rw [Equiv.apply_symm_apply]; exact (hy.unit * κ).isUnit
    have hX : hx.unit = hy.unit * κ := Units.ext (by simp)
    have hY : hy.unit = hx.unit * κ⁻¹ := by rw [hX, mul_inv_cancel_right]
    have hbn := bn_mul_succ_mul hx.unit κ⁻¹ (by linarith [one_le_sz' hx.unit]) zero_le_one (bn_sz_of_generalLinearGroup hx.unit) hk
    have h1 : 1 ≤ (n + 1 : ℝ) * sz hx.unit * 1 := by
      have := one_le_sz' hx.unit; nlinarith
    have hΦb := hΦ.2 _ _ h1 hbn
    rw [← hY] at hΦb
    unfold zf ex0
    rw [dif_pos hy, dif_pos hx]
    simp only [norm_mul, norm_ex, hdet, Complex.norm_real, norm_pow]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by linarith [one_le_sz' hx.unit] : (0:ℝ) ≤ sz hx.unit)]
    have hB : ‖Φ hy.unit‖ ≤ |B| * (n + 1 : ℝ) ^ r * sz hx.unit ^ r := by
      refine hΦb.trans ?_
      rw [mul_one, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
        (pow_nonneg (by linarith [one_le_sz' hx.unit]) r)
    have he := (Real.exp_pos ((s.re - (n + 1) / 2) * Real.log ‖(of y).det‖)).le
    calc ‖Φ hy.unit‖ * ‖Ψ y‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of y).det‖)
        ≤ (|B| * (n + 1 : ℝ) ^ r * sz hx.unit ^ r) * ‖Ψt (of.symm (of y * κ.val))‖ *
          Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of y).det‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB hΨ (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith [one_le_sz' hx.unit]) r))) he
      _ = _ := by ring
  · unfold zf ex0
    rw [dif_neg hy, zero_mul, zero_mul, norm_zero]
    positivity

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
