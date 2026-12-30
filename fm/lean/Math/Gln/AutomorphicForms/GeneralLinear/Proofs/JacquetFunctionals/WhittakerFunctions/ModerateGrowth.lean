import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → ExponentListShiftRules → WhittakerModerateGrowth₂ := by
  intro hk1d h3 hlst 𝕜 _ _ _ μ n c _ hl L R
  obtain ⟨N, C, hN⟩ := hl.cts L R
  obtain ⟨A, r, hA⟩ := h3 𝕜 n L R N
  refine ⟨N, r, C * A, fun z hz f hf B hB g C' hC' hg => ?_⟩
  have hNr : IsNearExponentList n L R (auxiliaryItem₄ L z) := by
    intro i hi
    have := (hlst n L z 0 0 0).2.1 ⟨i, hi⟩
    simp only at this
    rw [this]
    exact ⟨rfl, by simpa using (norm_le_pi_norm z ⟨i, hi⟩).trans hz⟩
  have h1 := (hA _ hNr f hf).2 B g C' hC' hg hB
  have h2 := hN z hz _ ((hk1d 𝕜 n _ f f hf hf).2.2.2.2 g) _ h1
  calc ‖Wf μ c (auxiliaryItem₄ L z) f g‖ ≤ C * (A * C' ^ r * B) := h2
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.JacquetWhittakerModerateGrowth
