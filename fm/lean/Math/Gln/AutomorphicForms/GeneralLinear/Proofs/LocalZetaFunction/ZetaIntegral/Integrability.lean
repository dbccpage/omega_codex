import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegrability
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet GeneralLinearForms.MatrixZetaIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.ReductionTheoryDef5 → MatrixZetaIntegrals.St_I → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AuxiliaryIntegralProperty := by
  intro hbas hln _ hI _ _ _ _ _ _ _ _ _ k _ _ _ n σ hσ
  have B := hbas k
  obtain ⟨P, hP⟩ := hI k n σ hσ
  refine ⟨P, fun C c F hF hb => ?_⟩
  obtain ⟨x₁, hx1, hx2⟩ := B.ex 1 (fun u => pv u c.val) (B.ae c.val)
  obtain ⟨y₁, hy1, hy2⟩ := B.ex 1 (fun u => pv u c⁻¹.val) (B.ae c⁻¹.val)
  have hxy : x₁ * y₁ = 1 := by
    refine B.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun u => ?_
    rw [map_mul, hx2, hy2, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  set z : (Ad k)ˣ := ⟨x₁, y₁, hxy, by rw [mul_comm]; exact hxy⟩ with hz
  have gze : ∀ x : Ad k, gz P c x = gz P 1 (x₁ * x) := fun x => by
    unfold gz
    have e1 : IsIntegralAdele₂ (c.val * x) ↔ IsIntegralAdele₂ (((1 : (Ad k)ˣ) : Ad k) * (x₁ * x)) := by
      unfold IsIntegralAdele₂
      refine forall_congr' fun u => ?_
      rw [Units.val_one, one_mul, map_mul, map_mul, hx2]
    rw [map_mul, hx1, one_mul]
    simp only [e1]
  have hvec : ∀ (y : G k n) i, MatrixZetaIntegrals.vec (blockScalarDiagonal n z * y).val i = x₁ * MatrixZetaIntegrals.vec y.val i := fun y i => by
    show ((diagonal fun c : Fin n => if c.val < n then (z : Ad k) else 1) * y.val) i.divNat i.modNat = _
    rw [diagonal_mul, if_pos (Fin.is_lt _)]; rfl
  have hgM : ∀ y : G k n, ∏ i, gz P c (MatrixZetaIntegrals.vec y.val i) = gzMatrixProd P (blockScalarDiagonal n z * y) := fun y => by
    unfold gzMatrixProd
    exact Finset.prod_congr rfl fun i _ => by rw [gze, hvec]
  have hlnd : ∀ y : G k n, lnd (blockScalarDiagonal n z * y) = lnd (blockScalarDiagonal n z : G k n) + lnd y := fun y => by
    unfold lnd; rw [map_mul, (hln k).mul]
  have h1 := hP.comp_mul_left (blockScalarDiagonal n z : G k n)
  have h2 : Integrable (fun y : G k n => gzMatrixProd P (blockScalarDiagonal n z * y) * Real.exp (σ * lnd y)) Measure.haar := by
    have := h1.const_mul (Real.exp (-(σ * lnd (blockScalarDiagonal n z : G k n))))
    refine this.congr (Eventually.of_forall fun y => ?_)
    show Real.exp (-(σ * lnd (blockScalarDiagonal n z : G k n))) * (gzMatrixProd P (blockScalarDiagonal n z * y) * Real.exp (σ * lnd (blockScalarDiagonal n z * y))) = _
    rw [hlnd, mul_add, Real.exp_add, Real.exp_neg]
    have := (Real.exp_pos (σ * lnd (blockScalarDiagonal n z : G k n))).ne'
    field_simp
  have hlc : Continuous fun y : G k n => lnd y := (hln k).cont.comp GeneralLinearGroup.continuous_det
  refine (h2.const_mul C).mono' (hF.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))).measurable).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_exp]
  have e : ((σ : ℂ) * (lnd y : ℂ)).re = σ * lnd y := by simp
  rw [e, ← mul_assoc, ← hgM]
  exact mul_le_mul_of_nonneg_right (hb y) (Real.exp_pos _).le

end GeneralLinearForms.Proofs₂.LocalZetaIntegrability
