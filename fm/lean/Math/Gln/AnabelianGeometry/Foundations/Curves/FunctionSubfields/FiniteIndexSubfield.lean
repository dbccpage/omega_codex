import Gln.AnabelianGeometry.Foundations.Curves.FunctionSubfields.TranscendenceBasis

noncomputable section

namespace PadicSections
namespace G

open Classical in
theorem isFunField_and_finiteDimensional_of_transcendental {F K : Type} [Field F] [Field K] [Algebra F K] (hK : B.IsFunField F K)
    (L : IntermediateField F K) {b : K} (hbL : b ∈ L) (hb : Transcendental F b) :
    B.IsFunField F L ∧ FiniteDimensional L K := by
  have hE := isAlgebraic_adjoin_of_transcendental₇ hK hb
  have hEL : IntermediateField.adjoin F {b} ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hbL)
  have hess : Algebra.EssFiniteType F K := IntermediateField.fg_top_iff.mp hK.1
  have hessE : Algebra.EssFiniteType (IntermediateField.adjoin F {b}) K :=
    Algebra.EssFiniteType.of_comp F _ K
  have hfinE : FiniteDimensional (IntermediateField.adjoin F {b}) K := finiteDimensional_of_essFiniteType_of_isAlgebraic
  let _ : Algebra (IntermediateField.adjoin F {b}) L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin F {b}) L K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hLalg : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := IntermediateField.adjoin F {b}) L
  have hessianLinearMap : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp F L K
  refine ⟨⟨?_, ?_, ?_⟩, finiteDimensional_of_essFiniteType_of_isAlgebraic⟩
  · obtain ⟨S, hS⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars hEL)
    have h2 : IntermediateField.adjoin F ({b} ∪ (S : Set K)) = L := by
      rw [← IntermediateField.adjoin_adjoin_left, hS]
      rfl
    have hfg : L.FG := ⟨insert b S, by rw [← h2, Finset.coe_insert, Set.insert_eq]⟩
    exact IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hfg)
  · have hb' : Transcendental F (⟨b, hbL⟩ : L) :=
      (transcendental_algebraMap_iff (algebraMap L K).injective).mp hb
    refine ⟨⟨b, hbL⟩, hb', ?_⟩
    have hi : AlgebraicIndependent F (fun _ : Unit => (⟨b, hbL⟩ : L)) :=
      (algebraicIndependent_unique_type_iff).mpr hb'
    have hle : Algebra.trdeg F L ≤ Algebra.trdeg F K :=
      trdeg_le_of_injective L.val Subtype.val_injective
    have hB := hi.isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [isFunField_trdeg_eq_one hK] at hle; simpa using hle)
    have := hB.isAlgebraic_field
    rwa [Set.range_const] at this
  · intro a ha
    have : IsAlgebraic F (a : K) := ha.algHom L.val
    obtain ⟨c, hc⟩ := hK.2.2 _ this
    exact ⟨c, Subtype.ext hc⟩

end G
end PadicSections
