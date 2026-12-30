import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleRootFunctionalContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_psi → TateZetaBumpBound → SimpleRootFunctionalBounded := by
  intro hpsi htzb 𝕜 _ _ _ μ n c p q ρ hSD hpq hρ L R
  obtain ⟨K, C₁, h1⟩ := htzb 𝕜 μ R hSD
  obtain ⟨hp1, hp2⟩ := hpsi 𝕜 μ n c p q ρ hSD.1 hpq hρ
  obtain ⟨C₂, h2⟩ := hp2 L R K
  refine ⟨K, C₁ * C₂, fun M hM χ hχ1 hχ2 f hf B hB => ?_⟩
  rw [mul_assoc]
  exact h1 _ χ _ (hp1 f hf.1).1 (hp1 f hf.1).2 (h2 M hM f hf B hB) hχ1 hχ2

end GeneralLinearForms.Proofs₂.SimpleRootFunctionalContinuity
