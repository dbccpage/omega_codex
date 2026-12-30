import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTransformTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def eL (g : GL (Fin n) 𝕜) : Mx n 𝕜 ≃L[ℝ] Mx n 𝕜 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => of.symm (g.val * of x)
    invFun := fun x => of.symm (g⁻¹.val * of x)
    map_add' := fun x y => by
      show of.symm (g.val * (of x + of y)) = _
      rw [Matrix.mul_add]; rfl
    map_smul' := fun c x => by
      show of.symm (g.val * (c • of x)) = _
      rw [Matrix.mul_smul]; rfl
    left_inv := fun x => by
      show of.symm (g⁻¹.val * (g.val * of x)) = x
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
    right_inv := fun x => by
      show of.symm (g.val * (g⁻¹.val * of x)) = x
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp }

def eR (g : GL (Fin n) 𝕜) : Mx n 𝕜 ≃L[ℝ] Mx n 𝕜 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => of.symm (of x * g.val)
    invFun := fun x => of.symm (of x * g⁻¹.val)
    map_add' := fun x y => by
      show of.symm ((of x + of y) * g.val) = _
      rw [Matrix.add_mul]; rfl
    map_smul' := fun c x => by
      show of.symm ((c • of x) * g.val) = _
      rw [Matrix.smul_mul]; rfl
    left_inv := fun x => by
      show of.symm (of x * g.val * g⁻¹.val) = x
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
    right_inv := fun x => by
      show of.symm (of x * g⁻¹.val * g.val) = x
      rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp }

theorem chg [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (e : Mx n 𝕜 ≃L[ℝ] Mx n 𝕜) (c : ℝ) (hc : 0 ≤ c) (h : (muM μ n n).map e = ENNReal.ofReal c • muM μ n n) (F : Mx n 𝕜 → ℂ) :
    ∫ x, F (e x) ∂muM μ n n = (c : ℂ) * ∫ x, F x ∂muM μ n n := by
  have := e.toHomeomorph.measurableEmbedding.integral_map (μ := muM μ n n) F
  have e1 : (∫ x, F (e x) ∂muM μ n n) = ∫ y, F y ∂(muM μ n n).map e := this.symm
  rw [e1, h, integral_smul_measure, ENNReal.toReal_ofReal hc]
  simp

theorem main : ArchimedeanRankinSelberg.St_lin → SchwartzTranslateFourier := by
  intro hlin 𝕜 _ _ _ μ hμ n g Ψ
  obtain ⟨-, -, hl, hr⟩ := hlin 𝕜 μ hμ n n
  have hc : 0 ≤ (md g.val.det)⁻¹ ^ n := by unfold md; positivity
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eL g) Ψ, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eR g) Ψ, fun x => rfl, fun y => ?_, fun x => rfl, fun y => ?_⟩
  · have := chg μ (eL g) _ hc (hl g) fun x => Ψ x * ek (of x * (of y * g⁻¹.val)).trace
    unfold MatrixFourierTransform₂
    refine Eq.trans ?_ this
    congr 1; funext x
    show Ψ (eL g x) * ek (of x * of y).trace = Ψ (eL g x) * ek (g.val * of x * (of y * g⁻¹.val)).trace
    congr 2
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm g.val, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  · have := chg μ (eR g) _ hc (hr g) fun x => Ψ x * ek (of x * (g⁻¹.val * of y)).trace
    unfold MatrixFourierTransform₂
    refine Eq.trans ?_ this
    congr 1; funext x
    show Ψ (eR g x) * ek (of x * of y).trace = Ψ (eR g x) * ek (of x * g.val * (g⁻¹.val * of y)).trace
    congr 2
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.val, ← Units.val_mul, mul_inv_cancel]; simp

end GeneralLinearForms.Proofs₂.FourierTransformTranslation
