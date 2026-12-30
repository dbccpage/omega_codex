import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddingsStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open NumberField

theorem ArtinAllFieldsProofs.Z.G.embSurj_holds : ArtinAllFieldsProofs.Z.G.EmbSurj := by
  unfold ArtinAllFieldsProofs.Z.G.EmbSurj
  intro K _ σ
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) ArtinSoluble.Qb.toC
    (ComplexEmbedding.lift ArtinSoluble.Qb σ) (Subsingleton.elim _ _)
  exact ⟨g.symm, by rw [ArtinSoluble.Z.K.embOf, ← RingHom.comp_assoc, hg, ComplexEmbedding.lift_comp_algebraMap]⟩
