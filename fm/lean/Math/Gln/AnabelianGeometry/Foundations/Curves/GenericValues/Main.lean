import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.AlgebraicValue
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.PrescribedValue

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem genericValuesStatement_holds : GenericValuesStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd L
  have hF := hmd.1
  have hΩ := hU.2.2.1
  have hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0 :=
    fun π n a x hx h0 => placeDivisorFirstStatement_holds p K k Ω hp hU C hmd L π n a x hx h0
  refine ⟨?_, fun P => ⟨C.generic_place_iff_forall_mem hF hΩ L P, ?_, ?_, ?_⟩⟩
  · intro hL
    obtain ⟨b, hb⟩ := exists_transcendental_of_trdeg_lt_aleph0 p K k Ω hU L hL
    obtain ⟨t, ht0, htc⟩ := C.exists_nonconstant_of_Md0 hmd
    have htL : t ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl ht0)
    obtain ⟨V, htV, hvt⟩ := C.exists_place_placeValue_eq hF hΩ htc b
    exact ⟨V, (C.generic_place_iff_forall_mem hF hΩ L V).2
      (C.mem_place_of_transcendental_placeValue hF hΩ L hLD V htL htV htc (hvt ▸ hb))⟩
  · intro hG a ha
    obtain ⟨f, hf, rfl⟩ := C.exists_placeValue_eq_of_mem_pointField hF hΩ L P hG ha
    exact ⟨⟨f, ⟨hf, rfl⟩, fun g hg => C.eq_of_placeValue_eq_of_generic_place hF hΩ L P hG hg.1 hf hg.2⟩,
      fun halg => C.placeValue_mem_of_isAlgebraic_of_generic_place hF hΩ L hLD P hG hf halg⟩
  · intro hnG a ha
    have hex : ∃ f ∈ C.FunctionSubfieldOver L, f ∉ algebraMap Ω C.F '' (L : Set Ω) ∧
        (f ∈ P.1 ∧ ∃ c ∈ L, P.1.valuation (f - algebraMap Ω C.F c) < 1) := by
      by_contra hno
      exact hnG fun f hf hfn hh => hno ⟨f, hf, hfn, hh⟩
    obtain ⟨f, hf, hfn, hfP, c, hc, hlt⟩ := hex
    have hvlf : C.vl P f = c := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ P hlt
    have hfc : f ∉ Set.range (algebraMap Ω C.F) := by
      rintro ⟨e, he⟩
      have hec : e = c := by
        rw [← he, C.placeValue_algebraMap₂ hF hΩ P] at hvlf
        exact hvlf
      exact hfn ⟨e, hec ▸ hc, he⟩
    have hb : IsAlgebraic L (C.vl P f) := by
      rw [hvlf]
      exact isAlgebraic_algebraMap (⟨c, hc⟩ : L)
    refine isAlgebraic_of_isAlgebraic_adjoin_singleton hb ?_
    refine C.isAlgebraic_of_mem_pointField L P (IntermediateField.adjoin L {C.vl P f})
      (fun c' hc' => IntermediateField.algebraMap_mem _ (⟨c', hc'⟩ : L)) ?_ a ha
    intro g hg hgP
    exact C.isAlgebraic_adjoin_placeValue hF hΩ L hLD P hf hfP hfc hg hgP
  · intro t htL htP htc
    refine ⟨⟨fun hG halg => ?_, fun htr => (C.generic_place_iff_forall_mem hF hΩ L P).2
      (C.mem_place_of_transcendental_placeValue hF hΩ L hLD P htL htP htc htr)⟩, ?_⟩
    · have hin := C.placeValue_mem_of_isAlgebraic_of_generic_place hF hΩ L hLD P hG htL halg
      refine hG t htL ?_ ⟨htP, C.vl P t, hin, C.valuation_sub_placeValue_lt_one_of_mem hF hΩ P htP⟩
      rintro ⟨c, -, hc⟩
      exact htc ⟨c, hc⟩
    · refine C.isAlgebraic_of_mem_pointField L P (IntermediateField.adjoin L {C.vl P t})
        (fun c' hc' => IntermediateField.algebraMap_mem _ (⟨c', hc'⟩ : L)) ?_
      intro g hg hgP
      exact C.isAlgebraic_adjoin_placeValue hF hΩ L hLD P htL htP htc hg hgP

end PadicSections.G.ThetaVarieties
