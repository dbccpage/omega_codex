import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExtensionSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem main : InfinitesimalCharacterAlongIff → InfinitesimalCharacterSubspace → PositiveDetKeepsInfinitesimalChar → St_loc → AdelisationInfinitesimalCharacter := by
  intro hinf1 hinfL hplI hloc n τ e R N φ Φ l hX hφ
  rw [hinf1]
  intro g
  obtain ⟨c₁, c₂, x₁, x₂, -, -, h⟩ := (hloc n τ e R N φ Φ hX).2 g
  obtain ⟨P, hP, hT⟩ := hinfL n (GL (Fin n) ℝ) (MonoidHom.id _) l hφ.1
  have h0 : pl φ ∈ P := (hP _).2 (hplI n φ l hφ)
  have h1 := P.smul_mem c₁ (hT _ h0 x₁).1
  have h2 := P.smul_mem c₂ (hT _ h0 x₂).1
  have h3 := (hP _).1 (P.add_mem h1 h2)
  convert h3 using 1
  funext y
  exact h y

end GeneralLinearForms.Proofs₂.ExtensionSmoothness
