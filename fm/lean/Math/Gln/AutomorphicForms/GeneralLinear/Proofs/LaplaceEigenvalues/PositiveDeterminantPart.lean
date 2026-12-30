import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.PositiveDeterminantPart
open GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ClassicalMaassForms.St_pos → PositiveDetRestrictionEigenvalue := by
  intro hp n φ c h
  obtain ⟨hw, hs⟩ := hp n φ
  refine ⟨hs h.1, fun g => ?_⟩
  have h2 := h.2 g
  have e : ∀ (f : GL (Fin n) ℝ → ℂ) (a b : Fin n),
      elementaryLieDerivative (MonoidHom.id _) a b (elementaryLieDerivative (MonoidHom.id _) b a f) = wd [(a, b), (b, a)] f := fun _ _ _ => rfl
  unfold glLaplacian at h2 ⊢
  simp only [e, hw] at h2 ⊢
  unfold pl
  split_ifs
  · exact h2
  · simp

end GeneralLinearForms.Proofs₂.PositiveDeterminantPart
