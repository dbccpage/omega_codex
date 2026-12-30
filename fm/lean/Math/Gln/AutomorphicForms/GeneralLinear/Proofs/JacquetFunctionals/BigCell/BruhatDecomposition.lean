import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BruhatDecompositionSimpleRoot
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : SignedSimpleRootBruhat → SimpleRootBruhatDecomposition := by
  intro h 𝕜 _ n p q y hpq
  obtain ⟨y₁, t, h1, h2, h3, h4, h5⟩ := h 𝕜 n p q y hpq
  exact ⟨y₁, t, h1, h2, Or.inl h3, by rw [h3, h4]; simp, h5⟩

end GeneralLinearForms.Proofs₂.BruhatDecompositionSimpleRoot
