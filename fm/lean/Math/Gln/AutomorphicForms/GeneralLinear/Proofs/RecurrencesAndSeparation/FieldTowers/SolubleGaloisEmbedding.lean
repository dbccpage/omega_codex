import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField Polynomial

namespace GeneralLinearForms.Proofs₂.SolubleGaloisEmbedding

theorem main : GeneralLinearForms.RecurrencesAndSeparation.St_s4 → GeneralLinearForms.RecurrencesAndSeparation.St_M := by
  intro h4 k L _ _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  set f := minpoly k α with hf
  have hsep : f.Separable := Algebra.IsSeparable.isSeparable k α
  have : CharZero f.SplittingField := charZero_of_injective_algebraMap (algebraMap k f.SplittingField).injective
  have : FiniteDimensional ℚ f.SplittingField := FiniteDimensional.trans ℚ k f.SplittingField
  refine ⟨f.SplittingField, inferInstance, ⟨⟩, inferInstance, ?_, ?_, ?_⟩
  · exact IsGalois.of_separable_splitting_field hsep
  · refine IntermediateField.nonempty_algHom_of_adjoin_splits (S := {α}) ?_ hα
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨hint, SplittingField.splits f⟩
  · intro hle
    have hdeg : f.natDegree = Module.finrank k L :=
      (Field.primitive_element_iff_minpoly_natDegree_eq k α).1 hα
    have hcard : Fintype.card (f.rootSet f.SplittingField) ≤ Fintype.card (Fin 4) := by
      rw [Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      exact (Polynomial.ncard_rootSet_le f f.SplittingField).trans (hdeg ▸ hle)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have : Group.IsSolvable (Equiv.Perm (Fin 4)) := h4
    have : Fact (f.map (algebraMap k f.SplittingField)).Splits := ⟨SplittingField.splits f⟩
    exact Group.isSolvable_of_isSolvable_injective
      (f := (Equiv.Perm.viaEmbeddingHom e).comp (Polynomial.Gal.galActionHom f f.SplittingField))
      ((Equiv.Perm.viaEmbeddingHom_injective e).comp (Polynomial.Gal.galActionHom_injective f f.SplittingField))

end GeneralLinearForms.Proofs₂.SolubleGaloisEmbedding
