import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantOperatorFirstLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

theorem main : DetArchimedeanInclusion := by
  intro k _ _ 𝕜 _ n w e y
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, infinitePlaceEmbedding, infinitePlaceEmbedding,
    GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb]
  congr 3
  simp [blockScalarDiagonal, dt, Matrix.det_fin_one]

end GeneralLinearForms.Proofs₂.DeterminantOperatorFirstLemma
