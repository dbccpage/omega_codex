import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InversionInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.St_hg → GeneralLinearForms.ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → GroupIntegralInversionInvariant := by
  intro h _ 𝕜 _ _ _ μ n F hμ
  obtain ⟨ν, _, _, hi, hF⟩ := h 𝕜 μ hμ n
  refine ⟨?_, ?_⟩
  · rw [(hF _).2, (hF F).2]
    exact integral_inv_eq_self F ν
  · rw [(hF _).1, (hF F).1]
    exact ⟨fun H => by simpa using H.comp_inv, fun H => H.comp_inv⟩

end GeneralLinearForms.Proofs₂.InversionInvariance
