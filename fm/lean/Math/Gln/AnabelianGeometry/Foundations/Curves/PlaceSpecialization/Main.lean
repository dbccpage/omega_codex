import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem placeSpecialization_of (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) : J8 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC s u rd rp _ hR
  have hc : C.HasLaurentCoefficients := laurentExpansion_Cf_holds p K k Ω hp hUm C hC
  have : IsAlgClosed Ω := hUm.2.2.1
  have : IsAlgClosure K k := hUm.2.1
  obtain ⟨-, hunif, -⟩ := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hsep := (hGn p K k Ω hp hUm C hC).2.1
  have h1 : ∀ V W : C.CurvePlace₂,
      rp V = W ↔ ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ W.1 → f ∈ V.1 ∧ s.SpecializesTo₂ (C.vl V f) (C.vl W f) :=
    fun V W => ⟨fun h => by subst h; exact Cv.specializesTo_placeValue_of_mem hR V,
      Cv.placeReduction_eq_of_values_specialize hc hunif hsep hR V W⟩
  refine ⟨h1, ?_, ?_⟩
  · intro L V hsL hCl hPt
    have hk0 : k0 K k Ω ≤ L := PadicSections.G.BaseAlgebraicClosureImage.k0_le IsAlgClosure.isAlgebraic L hCl.1
    apply (h1 V V).2
    intro f hf hfV
    refine ⟨hfV, ?_⟩
    have hfL : f ∈ C.FunctionSubfieldOver L :=
      Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hk0)) hf
    obtain ⟨a, haL, ha⟩ := hPt.2 f hfL hfV
    rw [Cv.placeValue_eq_of_valuation_sub_lt_one ha]
    exact hsL a haL
  · intro L V _ hres
    rw [hPv p K k Ω hp hUm C hC L (rp V)]
    intro f hf0 hfW
    obtain ⟨-, hT⟩ := Cv.specializesTo_placeValue_of_mem hR V f (Subfield.subset_closure (Or.inl hf0)) hfW
    exact hres _ _ hT

end PadicSections.G.ThetaVarieties
