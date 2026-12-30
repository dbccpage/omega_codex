import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CompactSupportIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.CompactSupportZetaIntegrals

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegralEntire
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → CompactSupportZetaIntegralsEntire := fun _ 𝕜 _ _ _ μ n w β g hμ hw hβ =>
  haveI := hμ
  ⟨(GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas.boundedOnStrips_ZL μ β hβ w hw g).1, (GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas.boundedOnStrips_ZR μ β hβ w hw g).1⟩

end GeneralLinearForms.Proofs₂.LocalZetaIntegralEntire
