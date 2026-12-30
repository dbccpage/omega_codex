import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part02

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem isAlgebraic_of_subfield_le₂ {Ω : Type} [Field Ω] (E F : Subfield Ω) (hEF : E ≤ F) (a : Ω)
    (h : IsAlgebraic E a) : IsAlgebraic F a := by
  obtain ⟨q, hq0, hqa⟩ := h
  refine ⟨q.map (Subfield.inclusion hEF), (Polynomial.map_ne_zero_iff (Subfield.inclusion hEF).injective).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hqa
  have e : (algebraMap F Ω).comp (Subfield.inclusion hEF) = algebraMap E Ω := by ext; rfl
  rw [e]; exact hqa

theorem valueRing_finite_trdeg (hGv : GenericValuesStatement) : ValueRingFiniteTrdeg := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ P hP
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  choose τ hτ using fun j => (hQ.2.1 j).1
  set t : Fin C.g → Ω := fun j => C.vl (P j) (τ j) with htdef
  set F : Subfield Ω := Subfield.closure (((k0 K k Ω).toSubfield : Set Ω) ∪ Set.range t) with hF
  refine ⟨C.g, t, ?_⟩
  let A : Subfield Ω := (algebraicClosure F Ω).toSubfield
  have hgen : ∀ a ∈ {z | ∃ i, ∃ f : C.F, f ∈ (Q i).1 ∧ f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ z = C.vl (P i) f},
      a ∈ A := by
    rintro _ ⟨i, f, hf, hfp, rfl⟩
    have hreg : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ (P i).1 := by
      intro g hg
      have h1 := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mp (hP i)
      exact h1 g (functionsOver_le_of_le C le_sup_left hg)
    have hGp : C.IsGenericPointOver (k0 K k Ω) (P i) := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mpr hreg
    have hfP : f ∈ (P i).1 := by
      have := hreg _ hfp
      rw [← (P i).1.valuation_le_one_iff] at this ⊢
      rw [map_pow] at this
      exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).mp this
    have hnc : τ i ∉ Set.range (algebraMap Ω C.F) := by
      rintro ⟨c, hc⟩
      exact not_mem_image_algebraMap_of_valuation_lt_one (Q i) (τ i) (hτ i).2.1 (fun h0 => B.Voc_unif_ne_zero (Q i) (hτ i).2
        (by rw [h0, map_zero])) Set.univ ⟨c, trivial, hc⟩
    have hgv := ((((hGv p K k Ω hp hU C hC (k0 K k Ω)).2 (P i)).2.2.2) (τ i) (hτ i).1
      (hreg _ (hτ i).1) hnc).2
    have hpow : C.vl (P i) f ^ p ∈ C.ptF (k0 K k Ω) (P i) := by
      rw [← placeValue_pow_char hC.1 (P i) f hfP]
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_, hfp, hreg _ hfp, rfl⟩)
    have halg := hgv _ hpow
    have hle : (IntermediateField.adjoin (k0 K k Ω) {C.vl (P i) (τ i)}).toSubfield ≤ F := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_mono
      rintro _ (⟨c, rfl⟩ | hc)
      · exact Or.inl c.2
      · rw [Set.mem_singleton_iff] at hc; exact Or.inr ⟨i, hc.symm⟩
    have halg' : IsAlgebraic F (C.vl (P i) f ^ p) := by
      refine isAlgebraic_of_subfield_le₂ _ F hle _ ?_
      exact halg
    have : IsAlgebraic F (C.vl (P i) f) := halg'.of_pow hp.pos
    exact mem_algebraicClosure_iff.mpr this
  intro a ha
  have : GenericValueRing C (k0 K k Ω) p Q P ≤ A.toSubring := Subring.closure_le.mpr hgen
  exact mem_algebraicClosure_iff.mp (this ha)

end PadicSections.G
