import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceEigenfunctionRegularity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues

theorem main : LaplaceEigenvalueReductionAlongMap → LaplaceEigenspaceTranslationStable → PositiveDetRestrictionEigenvalue → ClassicalMaassForms.St_loc → AdelicExtensionLaplaceEigenvalue := by
  intro hlap1 hlapL hplL hloc n τ e R N φ Φ c hX hφ
  rw [hlap1]
  intro g
  obtain ⟨c₁, c₂, x₁, x₂, -, -, h⟩ := (hloc n τ e R N φ Φ hX).2 g
  obtain ⟨P, hP, hT⟩ := hlapL n (GL (Fin n) ℝ) (MonoidHom.id _) c
  have h0 : pl φ ∈ P := (hP _).2 (hplL n φ c hφ)
  have h1 := P.smul_mem c₁ (hT _ h0 x₁).1
  have h2 := P.smul_mem c₂ (hT _ h0 x₂).1
  have h3 := (hP _).1 (P.add_mem h1 h2)
  convert h3 using 1
  funext y
  exact h y

end GeneralLinearForms.Proofs₂.LaplaceEigenfunctionRegularity
