import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CompactSupportNonvanishing

open MeasureTheory

namespace GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
open GeneralLinearForms.ArchimedeanParameters

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → CompactSupportZetaEntireNonzero := by
  intro _ 𝕜 _ _ _ μ ι _ n m hμ hm
  have : μ.IsAddHaarMeasure := hμ
  exact ⟨fun Ψ hΨ => part1 μ Ψ hΨ m hm, fun h1 s₀ => part2 μ m hm h1 s₀⟩

end GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
