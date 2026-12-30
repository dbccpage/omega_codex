import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExtensionRegularity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → ConverseTheoremPreliminaries.St_r1 → TwistsAndSmoothing.St_cont → ClassicalMaassForms.St_pos → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_loc → ClassicalMaassForms.AdelisationContinuous := by
  intro hb hg hr hc hp hq hl n τ R N φ Φ M hX hS hL
  obtain ⟨e, -⟩ := hg ℚ τ
  obtain ⟨-, q2, q3, -, -, -, q7⟩ := hq n τ e
  have C := hb.cmp ℚ n
  have hpl : Continuous (pl φ) := (hr n _ ((hp n φ).2 hS)).1
  refine hc ℚ n Φ M hL fun g => ?_
  obtain ⟨c₁, c₂, x₁, x₂, -, -, h⟩ := (hl n τ e R N φ Φ hX).2 g
  have key : ∀ y : GL (Fin n) (EE ℚ), Φ (jE y * g) =
      c₁ * pl φ (x₁ * (gr τ g⁻¹ * gr τ (jE y) * (gr τ g⁻¹)⁻¹)) + c₂ * pl φ (x₂ * (gr τ g⁻¹ * gr τ (jE y) * (gr τ g⁻¹)⁻¹)) := by
    intro y
    rw [← h, ← q7, ← q3 (jE y) (C.jE y).2]
    congr 1
    group
  simp only [key]
  have hy : Continuous fun y : GL (Fin n) (EE ℚ) => gr τ g⁻¹ * gr τ (jE y : G ℚ n) * (gr τ g⁻¹)⁻¹ :=
    (continuous_const.mul (q2.comp C.cont.2.1)).mul continuous_const
  exact (continuous_const.mul (hpl.comp (continuous_const.mul hy))).add
    (continuous_const.mul (hpl.comp (continuous_const.mul hy)))

end GeneralLinearForms.Proofs₂.ExtensionRegularity
