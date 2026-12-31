import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionMatrixProperties
open GeneralLinearForms.ReductionTheory

theorem glue (h1 : UnipotentSubgroupClosure) (h2 : UnipotentSubgroupClosure → UnipotentSubgroupNormalisation) (h3 : UnipotentSubgroupClosure → ColumnMatrixProperties) (h4 : BlockEmbeddingProperties) (h5 : DiagonalLastRowMapProperties) :
    St_mat := by
  intro R _ n
  obtain ⟨a1, a2, a3⟩ := h1 R n
  obtain ⟨b1, b2⟩ := h2 h1 R n
  obtain ⟨c1, c2, c3, c4⟩ := h3 h1 R n
  obtain ⟨d1, d2⟩ := h4 R n
  obtain ⟨e1, e2, e3⟩ := h5 R n
  exact ⟨a1, a2, a3, b1, b2, c1, c2, c3, c4, d1, d2, e1, e2, e3⟩

end GeneralLinearForms.Proofs₂.ReductionMatrixProperties
