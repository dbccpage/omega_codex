import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothOneParameterSubgroups
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ChainRuleAlongCurve := by
  intro 𝕜 _ n f hf z Y s hz
  obtain ⟨Φ, H⟩ := rep_one hf
  have hz' : HasDerivAt (fun u => vl (z u)) (uv Y) s := hz
  have := H.chain hz'
  rw [H.lieDeriv_eq_fderiv_of_rep]
  have e : uv ((z s).val * ((z s)⁻¹.val * Y)) = uv Y := by
    show ((z s).val * ((z s)⁻¹.val * Y) : Matrix _ _ 𝕜) = Y
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [e]
  exact this

end GeneralLinearForms.Proofs₂.SmoothOneParameterSubgroups
