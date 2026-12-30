import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.WordContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedLinearContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (Hy)

theorem main : SmoothVectorsStableUnderDerivatives → SmoothVectorTranslationBound → TranslateDerivativesSmooth → CoefficientJointContinuity := by
  intro htA htB htD k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 τ hcs h𝒱 hτ v hv
  have a := htA k 𝕜 μ ι A f M 𝒰 𝒱 hcs h𝒱
  have H : Hy A 𝒱 :=
    { tr := fun v hv => (a v hv).1
      sm := fun v hv => (a v hv).2.1
      dm := fun v hv i p => ((a v hv).2.2 i p).1
      dl := fun v hv i p => ((a v hv).2.2 i p).2.1
      dd := fun v hv i p => ((a v hv).2.2 i p).2.2.1
      nb := htB k 𝕜 μ ι A f M 𝒰 𝒱 hcs h𝒱
      ct := fun i w v hv => (htD k 𝕜 μ ι A f M 𝒰 𝒱 hcs h𝒱 i w v hv).1 }
  have hl : Lin A 𝒱 := fun v hv i p => ((a v hv).2.2 i p).2.2.2
  have c := cont_list H hl hv (Finset.univ : Finset ι).toList
  exact cont_tau H hl hτ c.1 c.2

end GeneralLinearForms.Proofs₂.IteratedLinearContinuity
