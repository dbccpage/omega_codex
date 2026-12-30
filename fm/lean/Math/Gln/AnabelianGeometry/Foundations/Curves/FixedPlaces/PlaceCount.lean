import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Step

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_place_comap_eq₆ (V : HPlace k F) :
    ∃ W : HPlace k E, W.1.comap (algebraMap F E) = V.1 := by
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₀ (algebraMap F E) V.1
  refine ⟨⟨W, fun c => ?_, ?_⟩, hW⟩
  · rw [IsScalarTower.algebraMap_apply k F E, ← ValuationSubring.mem_comap, hW]
    exact V.2.1 c
  · rintro rfl
    apply V.2.2
    rw [← hW]
    ext x
    simp

omit [IsScalarTower k F E] in
theorem places_over_insert_eq_union [DecidableEq (HPlace k F)] (T : Finset (HPlace k F)) (V : HPlace k F) :
    {W : HPlace k E | twOverS k F (insert V T) E W.1} =
      {W : HPlace k E | twOverS k F T E W.1} ∪ {W : HPlace k E | W.1.comap (algebraMap F E) = V.1} := by
  ext W
  simp only [twOverS, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨V', hV', h⟩
    rcases hV' with rfl | hV'
    · exact Or.inr h
    · exact Or.inl ⟨V', hV', h⟩
  · rintro (⟨V', hV', h⟩ | h)
    · exact ⟨V', Or.inr hV', h⟩
    · exact ⟨V, Or.inl rfl, h⟩

omit [IsScalarTower k F E] in
theorem disjoint_places_over_of_notMem (T : Finset (HPlace k F)) (V : HPlace k F) (hV : V ∉ T) :
    Disjoint {W : HPlace k E | twOverS k F T E W.1} {W : HPlace k E | W.1.comap (algebraMap F E) = V.1} := by
  rw [Set.disjoint_left]
  rintro W ⟨V', hV', h⟩ h2
  apply hV
  have : V' = V := Subtype.ext (h.symm.trans h2)
  exact this ▸ hV'

theorem card_le_ncard_places_over (T : Finset (HPlace k F))
    (hfin : {W : HPlace k E | twOverS k F T E W.1}.Finite) :
    T.card ≤ {W : HPlace k E | twOverS k F T E W.1}.ncard := by
  classical
  choose s hs using fun V : HPlace k F => exists_place_comap_eq₆ (E := E) V
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn s (fun V hV => ⟨V, hV, hs V⟩) ?_ hfin
  intro V _ V' _ h
  apply Subtype.ext
  rw [← hs V, ← hs V', h]

end G
end PadicSections
