import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetInductiveFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ExistsExtendedJacquetFamily → ExtendedFunctionalBounded → ExtendedFunctionalEntire → ExtendedFunctionalWhittakerType → ExtendedFunctionalEqJacquetIntegral → JacquetFunctionalUniqueness₂ → JacquetFunctionalRankRecursion := by
  intro hC hcts hhol htyp hint hU 𝕜 _ _ _ μ n c ι _ w k p hSD hc hS hl hl1
  obtain ⟨l', hX⟩ := hC 𝕜 μ n c ι w k p (lam μ c) hSD hc hS hl
  have hl' : IsLam (n := n + 1) μ c l' := ⟨hX.1, hcts 𝕜 μ n c ι w k p _ l' hSD hc hS hl hX, htyp 𝕜 μ n c ι w k p _ l' hSD hc hS hl hX,
    hhol 𝕜 μ n c ι w k p _ l' hSD hc hS hl hX, hint 𝕜 μ n c ι w k p _ l' hSD hc hS hl hX⟩
  refine ⟨hl1.nrm, fun L R a hG M hM A hA f hf => ?_⟩
  rw [hU 𝕜 μ (n + 1) c (lam μ c) l' hSD hl1 hl' M f hf]
  exact hX.2 L R a hG M hM A hA f hf

end GeneralLinearForms.Proofs₂.JacquetInductiveFormula
