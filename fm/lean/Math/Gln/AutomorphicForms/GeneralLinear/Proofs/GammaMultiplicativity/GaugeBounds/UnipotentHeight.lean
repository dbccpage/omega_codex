import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentHeight
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

theorem main : ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_sa → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ReductionTheory.St_uni → GodementJacquet.St_ht → St_hNk := by
  intro hom _ _ _ _ hmat huni hht k _ _ _ m
  obtain ⟨ν, B, -, -, -, -, -, -, -, -, ⟨C₁, hB⟩, hex, -⟩ := huni k m 0
  obtain ⟨Cb, hCb⟩ := ((hom k m).cpt C₁).exists_bound_of_continuousOn (hht k m).cont.continuousOn
  refine ⟨Cb, fun h y hy => ?_⟩
  have hz : IsUnipotentTrivialColumns₂ 0 y⁻¹ := ((hmat (Ad k) m).zs 0).2.2 y (((hmat (Ad k) m).z0 y).2.1.1 hy)
  obtain ⟨γ, hγ, -⟩ := hex y⁻¹ hz
  refine ⟨γ.1, ((hmat k m).z0 γ.1).2.1.2 γ.2, ?_⟩
  have e : rat γ.1 * h = rat γ.1 * y⁻¹ * (y * h) := by group
  rw [e]
  have h1 := ((hht k m).one (rat γ.1 * y⁻¹)).2.2.2 (y * h)
  have h2 := hCb _ (hB hγ)
  have h3 : 1 ≤ hh (y * h) := ((hht k m).one _).1
  rw [Real.norm_eq_abs] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) (by linarith))

end GeneralLinearForms.Proofs₂.UnipotentHeight
