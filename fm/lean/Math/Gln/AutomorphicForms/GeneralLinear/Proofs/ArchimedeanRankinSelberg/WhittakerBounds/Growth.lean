import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.WhittakerTypeRightTranslate → WhittakerTypeModerateGrowth := by
  intro h 𝕜 _ n c W hW
  letI : MeasurableSpace 𝕜 := borel 𝕜
  haveI : BorelSpace 𝕜 := ⟨rfl⟩
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact ((h 𝕜 (MeasureTheory.Measure.addHaar : Measure 𝕜) inferInstance n c W 1).1 hW).2

end GeneralLinearForms.Proofs₂.WhittakerModerateGrowth
