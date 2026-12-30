import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.DeterminantSpecialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem rationalPoint_of_rationalValue (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) : RationalPointOfRationalValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V t ht0 htinf htV hvk
  have h0 := c0_of p K k Ω hp hU
  have hk0 : IsAlgClosed (k0 K k Ω) := h0.1.1
  have hFL : ∀ x ∈ C.F₀, x ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hnc : t ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, rfl⟩; exact htinf (C.inf.2.1 c)
  have hG := ((hGv p K k Ω hp hU C hC (k0 K k Ω)).2 V).2.2.2 t (hFL t ht0) htV hnc
  refine (hPv p K k Ω hp hU C hC (k0 K k Ω) V).2 fun f hf hfV => ?_
  have ha : C.vl V f ∈ C.ptF (k0 K k Ω) V :=
    IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hFL f hf, hfV, rfl⟩)
  have halg := hG.2 _ ha
  have hbot : IntermediateField.adjoin (k0 K k Ω) {C.vl V t} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨_, hvk⟩, rfl⟩)
  have halg2 : IsAlgebraic (k0 K k Ω) (C.vl V f) :=
    isAlgebraic_of_intermediateField_subset (IntermediateField.adjoin (k0 K k Ω) {C.vl V t}) (k0 K k Ω) (fun x hx => by
      rw [hbot] at hx
      obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact y.2) halg
  have := IntermediateField.isAlgebraic_adjoin_simple halg2.isIntegral
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin (k0 K k Ω) {C.vl V f})
  have hmem : C.vl V f ∈ (⊥ : IntermediateField (k0 K k Ω) Ω) :=
    hb ▸ IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hy]; exact y.2

theorem genericValues_algebraicIndependent (hGv : GenericValuesStatement) : GenericValuesAlgebraicIndependent := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L P t hL hP ht0 htinf htV
  have hnc : t ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨c, rfl⟩; exact htinf (C.inf.2.1 c)
  have hFL : ∀ L' : IntermediateField K Ω, t ∈ C.FunctionSubfieldOver L' := fun L' => Subfield.subset_closure (Or.inl ht0)
  have hPinf : ∀ j, P j ≠ C.inf := by
    intro j hj
    have := ((hGv p K k Ω hp hU C hC (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i))).2 (P j)).1.1 (hP j) t (hFL _)
    rw [hj] at this; exact htinf this
  have hT : ∀ j, Transcendental (↥((L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i)) : IntermediateField K Ω)) (C.vl (P j) t) := fun j =>
    (((hGv p K k Ω hp hU C hC (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i))).2 (P j)).2.2.2 t (hFL _) (htV _ (hPinf j)) hnc).1.1 (hP j)
  have key : ∀ T : Finset (Fin C.g), AlgebraicIndepOn L (fun j => C.vl (P j) t) (T : Set (Fin C.g)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact algebraicIndependent_empty_type_iff.2 (algebraMap L Ω).injective
    | insert j T hj ih =>
      rw [Finset.coe_insert]
      refine ih.insert fun halg => hT j ?_
      have hle : L ≤ (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i)) := le_sup_left
      have hsub : Algebra.adjoin L ((fun j => C.vl (P j) t) '' (T : Set (Fin C.g))) ≤
          (IntermediateField.extendScalars hle).toSubalgebra := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, hi, rfl⟩
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        show C.vl (P i) t ∈ IntermediateField.extendScalars hle
        rw [IntermediateField.mem_extendScalars]
        refine le_sup_right (a := L) ?_
        refine (le_iSup₂_of_le i hij le_rfl : C.ptF L (P i) ≤ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i)) ?_
        exact IntermediateField.subset_adjoin K _ (Or.inr ⟨t, hFL L, htV _ (hPinf i), rfl⟩)
      refine isAlgebraic_of_injective_of_algebraMap_comp (R := Algebra.adjoin L ((fun j => C.vl (P j) t) '' (T : Set (Fin C.g))))
        (S := ↥((L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i)) : IntermediateField K Ω))
        { toFun := fun y => ⟨y.1, (IntermediateField.mem_extendScalars hle).1 (hsub y.2)⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
        (fun a b hab => Subtype.ext (by have h2 := congrArg Subtype.val hab; exact h2)) (fun _ => rfl) halg
  have := key Finset.univ
  rw [Finset.coe_univ] at this
  exact AlgebraicIndepOn.univ.1 this

end PadicSections.G.ThetaVarieties
