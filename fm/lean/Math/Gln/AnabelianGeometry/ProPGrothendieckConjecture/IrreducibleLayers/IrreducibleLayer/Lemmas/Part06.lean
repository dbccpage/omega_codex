import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Cardinal NumberField
theorem closureStatement_holds : FiniteOverTranscendentalClosure := by
  intro K _ _
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨c, T, i, f⟩ L _ _ _ d => ⟨?_, algebraMap K L '' T, ?_, ?_⟩⟩
  · obtain ⟨s, e⟩ := h
    rw [← mk_congr (topEquiv (F := ℚ) (E := K)).toEquiv, ← e]
    refine (cardinalMk_adjoin_le ℚ _).trans (max_le (max_le ?_ ?_) aleph0_le_continuum) <;> exact mk_le_aleph0.trans aleph0_le_continuum
  · obtain ⟨T, b⟩ := exists_isTranscendenceBasis ℚ K
    have := fg_top_iff.1 h
    have : Algebra.EssFiniteType (adjoin ℚ T) K := .of_comp ℚ _ _
    have a := b.isAlgebraic_field
    rw [Subtype.range_coe] at a
    exact ⟨T, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le c aleph0_le_continuum)
  · exact (algebraicIndependent_image (algebraMap K L).injective.injOn).1 (i.map' (f := IsScalarTower.toAlgHom ℚ K L) (algebraMap K L).injective)
  · have : Module.Finite (adjoin ℚ T) L := .trans K L
    let j : adjoin ℚ T →+* adjoin ℚ (algebraMap K L '' T) := (algebraMap (adjoin ℚ T) L).codRestrict _ fun x =>
      (adjoin_map ℚ T (IsScalarTower.toAlgHom ℚ K L)).le ⟨x, x.2, rfl⟩
    let _ := j.toAlgebra
    have : IsScalarTower (adjoin ℚ T) (adjoin ℚ (algebraMap K L '' T)) L := .of_algebraMap_eq fun _ => rfl
    exact .of_restrictScalars_finite (adjoin ℚ T) _ _
end ProPGrothendieck.IR.SingleIrreducibleLayer
