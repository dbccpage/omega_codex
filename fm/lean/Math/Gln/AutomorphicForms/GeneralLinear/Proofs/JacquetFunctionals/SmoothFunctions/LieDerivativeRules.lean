import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieDerivativeRules₂
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_k1 → LieDerivativeRules := by
  intro _ 𝕜 _ n f f' hf hf' X
  obtain ⟨Φ, H⟩ := rep_one hf
  obtain ⟨Φ', H'⟩ := rep_one hf'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y r
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, H.lieDeriv_eq_fderiv_of_rep]
    have e : uv (x.val * (r • X + Y)) = r • uv (x.val * X) + uv (x.val * Y) := by
      show (x.val * (r • X + Y) : Matrix _ _ 𝕜) = r • (x.val * X) + x.val * Y
      rw [mul_add, Matrix.mul_smul]
    rw [e, map_add, map_smul, Complex.real_smul, smul_eq_mul]
  · intro g x
    have h1 := (H.chain (curve x g X)).deriv
    have e0 : li X (fun x => f (x * g)) x = deriv (fun t : ℝ => f (x * oneParameterExp X t * g)) 0 := rfl
    rw [e0, h1, oneParameterCurve_zero, mul_one, H.lieDeriv_eq_fderiv_of_rep]
    congr 1
    show (x.val * X * g.val : Matrix _ _ 𝕜) = (x * g).val * (g⁻¹.val * X * g.val)
    rw [Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g.val g⁻¹.val, Units.mul_inv, Matrix.one_mul]
  · intro g x
    exact (lieDeriv_mul_eq_lieDeriv_translate_left f X g x).symm
  · intro c
    funext x
    have h1 := H.chain (curve1 x X)
    have h2 := H'.chain (curve1 x X)
    simp only [Pi.add_apply, Pi.smul_apply, lieDeriv_eq_deriv]
    rw [h1.deriv, h2.deriv]
    exact ((h1.const_smul c).add h2).deriv
  · funext x
    have h1 := H.chain (curve1 x X)
    have h2 := H'.chain (curve1 x X)
    simp only [Pi.add_apply, Pi.mul_apply, lieDeriv_eq_deriv]
    rw [h1.deriv, h2.deriv]
    have := (h1.mul h2).deriv
    simp only [oneParameterCurve_zero, mul_one] at this ⊢
    exact this

end GeneralLinearForms.Proofs₂.LieDerivativeRules₂
