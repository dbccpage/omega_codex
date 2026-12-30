import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.EmbeddingExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.LinearDisjointnessVariant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.UnramifiedLayer

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem towerEmbedding_of_descent (hSet : RankOneOverPlace) (hK : ConstantReductionRankOne)
    (hC : UnramifiedLExtensionDescent) : TowerEmbeddingExists := by
  have hU := embeddedLayerUnramified_of_rankOne hSet hK
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk S hS
  have : IsAlgClosed AA := hAA
  have : Algebra.IsAlgebraic L A := hB.2.2.2.1
  obtain ⟨ι, hι⟩ := exists_ringHom_extending_algebraMap L A F AA (twT k L A l S)
  let Q0 : Subfield A := (Subfield.comap ι (twT A F AA l (ConstantPlacesOver k L A F S)).toSubfield).map
        (twT k L A l S).val.toRingHom
  let Q : IntermediateField L A := Q0.toIntermediateField (fun a => Subfield.mem_map.2
    ⟨algebraMap L (twT k L A l S) a, by
        show ι _ ∈ twT A F AA l (ConstantPlacesOver k L A F S)
        rw [hι]; exact IntermediateField.algebraMap_mem _ _, rfl⟩)
  have hTQ : twT k L A l S ≤ Q := by
    refine iSup_le fun E => ?_
    have hle : E.1 ≤ twT k L A l S := le_iSup_of_le E le_rfl
    intro e he
    let ιE : E.1 →+* AA := ι.comp (IntermediateField.inclusion hle).toRingHom
    have hιE : ∀ a : L, ιE (algebraMap L E.1 a) = algebraMap F AA (algebraMap L F a) := by
      intro a
      show ι (IntermediateField.inclusion hle (algebraMap L E.1 a)) = _
      rw [AlgHom.commutes]; exact hι a
    obtain ⟨h1, h2, h3, h4⟩ := hU k L A F AA l hB hAA hAlg hl hlk S hS E.1 E.2.1 E.2.2.1
      E.2.2.2.1 E.2.2.2.2 ιE hιE
    have hK : IntermediateField.adjoin F (Set.range ιE) ≤ twT A F AA l (ConstantPlacesOver k L A F S) :=
      le_iSup_of_le (⟨_, h1, h2, h3, h4⟩ : {E : IntermediateField F AA // FiniteDimensional F E ∧
        IsGalois F E ∧ (∃ a : ℕ, Module.finrank F E = l ^ a) ∧
        twUnramOff A F AA (ConstantPlacesOver k L A F S) E}) le_rfl
    refine Subfield.mem_map.2 ⟨⟨e, hle he⟩, ?_, rfl⟩
    show ι _ ∈ twT A F AA l (ConstantPlacesOver k L A F S)
    exact hK (IntermediateField.subset_adjoin F _ ⟨⟨e, he⟩, rfl⟩)
  have key : ∀ y, ι y ∈ twT A F AA l (ConstantPlacesOver k L A F S) := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 (show (y : A) ∈ Q0 from hTQ y.2)
    have : x = y := Subtype.ext hxy
    rw [← this]; exact hx
  have mono : twT A F AA l (ConstantPlacesOver k L A F S) ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    proLTower_mono_places A F AA l _ _ (fun P hP => Or.inl hP)
  let io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    ι.codRestrict (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (fun y => mono (key y))
  have hr : ((twT A F AA l (ConstantAndGenericPlaces k L A F S)).val : _ → AA) '' Set.range io = Set.range ι := by
    rw [← Set.range_comp]; rfl
  refine ⟨io, fun a => Subtype.ext (hι a), fun J b hb => ?_, fun x => ?_⟩
  · exact LinearIndependent.of_comp (twT A F AA l (ConstantAndGenericPlaces k L A F S)).val.toLinearMap
      (by
        have : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
        exact linearIndependent_map_of_isSeparable hSet hK hB _ ι hι J b hb)
  · have hmap := IntermediateField.adjoin_map F (Set.range io)
      (twT A F AA l (ConstantAndGenericPlaces k L A F S)).val
    rw [hr] at hmap
    constructor
    · intro hx
      have hle : twT A F AA l (ConstantPlacesOver k L A F S) ≤ IntermediateField.adjoin F (Set.range ι) :=
        iSup_le fun E => hC k L A F AA l hB hAA hAlg hl hlk S hS ι hι E.1 E.2.1 E.2.2.1
          E.2.2.2.1 E.2.2.2.2
      have : x ∈ (IntermediateField.adjoin F (Set.range io)).map
          (twT A F AA l (ConstantAndGenericPlaces k L A F S)).val := by rw [hmap]; exact hle hx
      obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 this
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have : (y : AA) ∈ (IntermediateField.adjoin F (Set.range io)).map
          (twT A F AA l (ConstantAndGenericPlaces k L A F S)).val := (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
      rw [hmap] at this
      exact (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact key z)) this

end G
end PadicSections
