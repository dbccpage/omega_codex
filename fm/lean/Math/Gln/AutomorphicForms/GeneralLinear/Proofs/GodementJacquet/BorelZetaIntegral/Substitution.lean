import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

def LeftMulHomeomorph (κ : GL (Fin n) K) : Mx n K ≃ₜ Mx n K where
  toFun x := of.symm (κ.val * of x)
  invFun x := of.symm ((κ⁻¹).val * of x)
  left_inv x := by simp [← Matrix.mul_assoc]
  right_inv x := by simp [← Matrix.mul_assoc]
  continuous_toFun := by
    show Continuous fun x : Mx n K => (κ.val * of x : Matrix (Fin n) (Fin n) K)
    exact continuous_const.matrix_mul continuous_id
  continuous_invFun := by
    show Continuous fun x : Mx n K => ((κ⁻¹).val * of x : Matrix (Fin n) (Fin n) K)
    exact continuous_const.matrix_mul continuous_id

theorem det_meas : Measurable fun x : Mx n K => Real.log ‖(of x).det‖ := by
  have hc : Continuous (fun x : Mx n K => (of x).det) := Continuous.matrix_det continuous_id
  exact Real.measurable_log.comp (measurable_norm.comp hc.measurable)

theorem measurable_GG (f : GL (Fin n) K → ℂ) (hf : Measurable (ex0 f)) (Ψ : Mx n K → ℂ) (hΨ : Continuous Ψ) (s : ℂ) :
    Measurable (GG f Ψ s) := by
  unfold GG
  exact (hf.mul hΨ.measurable).mul (Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp det_meas)))

theorem subst (hL : Lc μ Kp Ts) (hlin : St_lin) (f : GL (Fin n) K → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (κ : GL (Fin n) K)
    (hκ : κ ∈ Kp n) : LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ f s κ = ∫ x, GG f (lt κ⁻¹ Ψ) s x ∂muM μ n n := by
  have hd : ‖κ.val.det‖ = 1 := ((hL.cpt n).2 κ hκ).2.1
  have hmap := (hlin K μ Kp Ts hL).2 n n |>.2.2.1 κ
  rw [hd, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hmap
  have hmp : MeasurePreserving (LeftMulHomeomorph κ).toMeasurableEquiv (muM μ n n) (muM μ n n) :=
    ⟨(LeftMulHomeomorph κ).toMeasurableEquiv.measurable, hmap⟩
  rw [← hmp.integral_comp' (GG f (lt κ⁻¹ Ψ) s)]
  unfold LocalGodementJacquetZeta
  congr 1; ext x
  show _ = GG f (lt κ⁻¹ Ψ) s (of.symm (κ.val * of x))
  unfold GG ex0 lt
  have hdet : Real.log ‖(of (of.symm (κ.val * of x))).det‖ = Real.log ‖(of x).det‖ := by
    rw [Equiv.apply_symm_apply, Matrix.det_mul, norm_mul, hd, one_mul]
  have hΨ : Ψ ((κ⁻¹).val * of (of.symm (κ.val * of x))) = Ψ x := by
    rw [Equiv.apply_symm_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]; rfl
  rw [hdet, hΨ]
  by_cases hu : IsUnit (of x)
  · have hu' : IsUnit (of (of.symm (κ.val * of x))) := by rw [Equiv.apply_symm_apply]; exact κ.isUnit.mul hu
    rw [dif_pos hu, dif_pos hu']
    congr 3
    exact Units.ext (by simp)
  · have hu' : ¬ IsUnit (of (of.symm (κ.val * of x))) := by
      rw [Equiv.apply_symm_apply]; intro h; apply hu
      have := (κ⁻¹).isUnit.mul h
      rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
    rw [dif_neg hu, dif_neg hu']
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
