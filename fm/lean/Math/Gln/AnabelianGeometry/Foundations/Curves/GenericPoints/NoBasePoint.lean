import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.NonconstantPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

attribute [local instance] constantCompositumAlgebraConstants constantCompositumAlgebraBase constantCompositumAlgebraTop

theorem independentPointAvoidsBaseLocus_holds : independentPointAvoidsBaseLocus := by
  intro κ₀ L Ω F _ _ _ _ _ _ _ _ _ _ g hF hg x0 i hi w hind hmem h1 KK hRR
  have htr : ∀ j, Transcendental κ₀ (vl (w j) (algebraMap L F x0)) := fun j => hind.transcendental j
  have halg := isAlgebraic_adjoin_of_transcendental_placeValue hF (w 0) x0 (hmem 0) (htr 0)
  set t : Fin (i + 1) → Ω := fun j => vl (w j) (algebraMap L F x0) with ht_def
  haveI hk' : IsAlgClosed (algClosureOfInitValues (κ₀ := κ₀) t) := isAlgClosed_algClosureOfInitValues t
  obtain ⟨hF1, hF2⟩ := constantCompositumIsFunctionField_holds κ₀ L Ω F hF (algClosureOfInitValues (κ₀ := κ₀) t) hk'
  obtain ⟨up, hup, hdiv, -⟩ := curveBaseChange_places_holds (algClosureOfInitValues (κ₀ := κ₀) t)
    (constantCompositumSubfield (L := L) (F := F) (algClosureOfInitValues (κ₀ := κ₀) t)) Ω F hF2
  have hy : ∀ j : Fin i, ∃ y, w (Fin.castSucc j) = up y := by
    intro j
    apply place_eq_lift_of_values_mem_intermediate (algClosureOfInitValues (κ₀ := κ₀) t) hF up hup
    intro f _
    exact mem_algClosureOfInitValues_of_isAlgebraic t j _
      (place_value_isAlgebraic_adjoin_generator_value hF (w _) (algebraMap_mem_place_of_transcendental_placeValue hF _ x0 (hmem _) (htr _)) x0 halg f)
  choose y hy using hy
  have hlast : ∀ z, w (Fin.last i) ≠ up z := by
    refine ne_liftedPlace_of_value_not_constant hF2 up hup (w (Fin.last i))
      (algebraMap L (constantCompositumSubfield (L := L) (F := F) (algClosureOfInitValues (κ₀ := κ₀) t)) x0) (hmem _) ?_
    rintro ⟨c, hc⟩
    apply last_not_mem_algClosureOfInitValues t hind
    have hc' : t (Fin.last i) = (c : Ω) := hc.symm
    rw [hc']
    exact c.2
  have hgL := curveBaseChange_third_part_holds κ₀ L _ _ hF1 g hg
  have hgF := curveBaseChange_third_part_holds κ₀ L Ω F hF g hg
  obtain ⟨ω, hω0, hω, hv⟩ := exists_section_not_vanishing_at_nonconstant_place hF2 up hup hdiv hgL hgF KK hRR i hi y (w (Fin.last i)) hlast
  have hsum : ∑ j : Fin i, Finsupp.single (w (Fin.castSucc j)) (1 : ℤ) =
      ∑ j : Fin i, Finsupp.single (up (y j)) (1 : ℤ) := by
    simp only [hy]
  rw [hsum]
  exact ⟨ω, hω0, hω, hv⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
