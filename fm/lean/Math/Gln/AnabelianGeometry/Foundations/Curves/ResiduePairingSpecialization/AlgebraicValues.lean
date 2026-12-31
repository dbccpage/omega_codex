import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.GaloisStableSets
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.GaloisActionValuation
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.RationalDivisorFixed
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem trdeg_sup_iSup_pointField_lt_aleph0 (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (E : IntermediateField K Ω) (hE : Algebra.trdeg K E < Cardinal.aleph0) (S : Finset C.CurvePlace₂) :
    Algebra.trdeg K ↥(E ⊔ ⨆ y ∈ S, C.ptF E y) < Cardinal.aleph0 := by
  induction S using Finset.induction_on with
  | empty =>
    have e : E ⊔ (⨆ y ∈ (∅ : Finset C.CurvePlace₂), C.ptF E y) = E := by simp
    rw [e]; exact hE
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    have e : E ⊔ (C.ptF E a ⊔ ⨆ y ∈ s, C.ptF E y) = (E ⊔ ⨆ y ∈ s, C.ptF E y) ⊔ C.ptF E a := by
      rw [sup_comm (C.ptF E a), sup_assoc]
    rw [e]
    exact (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt
      (Cardinal.add_lt_aleph0 ih (trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC E hE a))

theorem not_generic_of_mem_support (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (E : IntermediateField K Ω) (hkE : k0 K k Ω ≤ E) (hE : Algebra.trdeg K E < Cardinal.aleph0)
    (Y : C.Dv) (hY : Y ∈ RationallySpannedDivisors C E) (x : C.CurvePlace₂) (hx : x ∈ Y.support) : ¬ C.IsGenericPointOver E x := by
  intro hgx
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set L' := E ⊔ ⨆ y ∈ Y.support, C.ptF E y with hL'
  have htr := trdeg_sup_iSup_pointField_lt_aleph0 hp hU C hC E hE Y.support
  obtain ⟨Q, hQ⟩ := (genericValuesStatement_holds p K k Ω hp hU C hC L').1 htr
  have hEL : E ≤ L' := le_sup_left
  have hQreg : ∀ f ∈ C.FunctionSubfieldOver L', f ∈ Q.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC L').2 Q).1.1 hQ
  have hQE : C.IsGenericPointOver E Q := ((genericValuesStatement_holds p K k Ω hp hU C hC E).2 Q).1.2
    (fun f hf => hQreg f (functionsOver_mono_field hEL hf))
  obtain ⟨σ, hσ, hσx⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC E x hkE hgx).2 (AlgEquiv.refl) Q hE
    (by convert hQE; ext a; simp [IntermediateField.mem_map])
  have hσE : ∀ c ∈ E, σ c = c := fun c hc => by rw [hσ c hc]; rfl
  have hYQ : Q ∈ Y.support := by
    rw [Finsupp.mem_support_iff, ← hσx]
    have e := GaloisActionOnPlaces₃.galoisDivisor_apply C hC σ Y x
    rw [DivisorDegreeGaloisFixed.galoisConj_eq_self_of_mem_gl hp hU hC σ hσE hY] at e
    rw [e]
    exact Finsupp.mem_support_iff.1 hx
  obtain ⟨t, htL, ht⟩ := hC.2.2.2.2.2.2.2.1.1
  have ht0 : t ≠ 0 := uniformizer_ne_zero₄ ht
  have hvt0 : C.inf.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hnc : ∀ f : C.F, (f = t ∨ f = t⁻¹) → ∀ c : Ω, f ≠ algebraMap Ω C.F c := by
    intro f hf c hfc
    by_cases hc : c = 0
    · rw [hc, map_zero] at hfc
      rcases hf with h | h
      · exact ht0 (h ▸ hfc)
      · exact ht0 (inv_eq_zero.1 (h ▸ hfc))
    · have hv := ExpansionUnderAutomorphism.val_const C C.inf hc
      rw [← hfc] at hv
      rcases hf with h | h
      · rw [h] at hv; exact absurd hv (ne_of_lt ht.1)
      · rw [h, map_inv₀] at hv
        exact absurd (inv_eq_one.1 hv) (ne_of_lt ht.1)
  have hmem : ∃ f, (f = t ∨ f = t⁻¹) ∧ f ∈ Q.1 := by
    rcases Q.1.mem_or_inv_mem t with h | h
    · exact ⟨t, Or.inl rfl, h⟩
    · exact ⟨t⁻¹, Or.inr rfl, h⟩
  obtain ⟨f, hf, hfQ⟩ := hmem
  have hfL : f ∈ C.FunctionSubfieldOver ⊥ := by
    rcases hf with h | h
    · rw [h]; exact htL
    · rw [h]; exact inv_mem htL
  have hfE : f ∈ C.FunctionSubfieldOver E := functionsOver_mono_field bot_le hfL
  have hfL' : f ∈ C.FunctionSubfieldOver L' := functionsOver_mono_field hEL hfE
  have hval : C.vl Q f ∈ L' := by
    have h1 : C.vl Q f ∈ C.ptF E Q := IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hfE, hfQ, rfl⟩)
    have h2 : C.ptF E Q ≤ L' := le_sup_of_le_right (le_iSup₂_of_le Q hYQ le_rfl)
    exact h2 h1
  refine hQ f hfL' ?_ ⟨hfQ, C.vl Q f, hval, PlaceValueLinearity.valuation_sub_value_lt_one₄ C hC.1 Q f hfQ⟩
  rintro ⟨c, -, hc⟩
  exact hnc f hf c hc.symm

theorem isAlgebraic_value_of_mem_support (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (E : IntermediateField K Ω) (hkE : k0 K k Ω ≤ E) (hE : Algebra.trdeg K E < Cardinal.aleph0)
    (Y : C.Dv) (hY : Y ∈ RationallySpannedDivisors C E) (x : C.CurvePlace₂) (hx : x ∈ Y.support) (g : C.F) (hg : g ∈ C.FunctionSubfieldOver E)
    (hgx : g ∈ x.1) : IsAlgebraic E (C.vl x g) := by
  have h1 := not_generic_of_mem_support hp hU C hC E hkE hE Y hY x hx
  exact ((genericValuesStatement_holds p K k Ω hp hU C hC E).2 x).2.2.1 h1 _
    (IntermediateField.subset_adjoin _ _ (Or.inr ⟨g, hg, hgx, rfl⟩))

end L

end PadicSections.G.Mv
