import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.St_hg → GroupIntegralTranslationInvariant := by
  intro h 𝕜 _ _ _ μ hμ n F g
  obtain ⟨ν, h1, h2, -, H⟩ := h 𝕜 μ hμ n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(H _).2, (H F).2]; exact integral_mul_left_eq_self F g
  · rw [(H _).2, (H F).2]; exact integral_mul_right_eq_self F g
  · rw [(H _).1, (H F).1]; exact ⟨fun h => by simpa using h.comp_mul_left g⁻¹, fun h => h.comp_mul_left g⟩
  · rw [(H _).1, (H F).1]; exact ⟨fun h => by simpa using h.comp_mul_right g⁻¹, fun h => h.comp_mul_right g⟩

end GeneralLinearForms.Proofs₂.GroupIntegralInvariance
