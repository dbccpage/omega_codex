import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyClosure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldFamilies

theorem top (L E M : Type) [Field L] [NumberField L] [Field E] [Field M] [NumberField M] [Algebra L M] [IsGalois ℚ M]
    (h : ∀ g : Gal(M/L), (∀ (j : E →+* M) x, g (j x) = j x) → g = 1) :
    Algebra.adjoin L {z : M | ∃ (j : E →+* M) (x : E), j x = z} = ⊤ := by
  have : IsGalois L M := IsGalois.tower_top_of_isGalois ℚ L M
  set s : Set M := {z : M | ∃ (j : E →+* M) (x : E), j x = z}
  have h1 : (IntermediateField.adjoin L s).fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine h g fun j x => ?_
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg (j x) (IntermediateField.subset_adjoin L s ⟨j, x, rfl⟩)
  have h2 : IntermediateField.adjoin L s = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin L s), h1]
    exact IntermediateField.fixedField_bot
  have h3 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := L) (S := s)
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  rw [← h3, h2, IntermediateField.top_toSubalgebra]

theorem step (hc : NumberFieldPlaces.ComplexConjugationRules) (hk : EisensteinSums.CompositumGaloisClosureExists) (L E : Type) [Field L] [NumberField L] [Field E] [NumberField E] [IsGalois ℚ L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), IsGalois ℚ M ∧ Nonempty (L →+* M) ∧ Nonempty (E →+* M) ∧
      (IsTotallyReal L → IsTotallyReal E → IsTotallyReal M) ∧ (HasUniformConjugation L → HasUniformConjugation E → HasUniformConjugation M) := by
  obtain ⟨M, _, _, _, _, hG, -, hf, hr⟩ := hk ℚ L E
  refine ⟨M, inferInstance, inferInstance, hG, ⟨algebraMap L M⟩, ⟨algebraMap E M⟩, hr, fun hL hE => ?_⟩
  refine (hc L M).2.2.2 _ (top L E M hf) ?_ hL
  rintro _ ⟨j, x, rfl⟩
  obtain ⟨y, hy⟩ := hE x
  exact ⟨j y, fun φ => hy (φ.comp j)⟩

theorem cjQ : HasUniformConjugation ℚ := fun x => ⟨x, fun φ => by simp⟩

theorem main : NumberFieldPlaces.ComplexConjugationRules → EisensteinSums.CompositumGaloisClosureExists → CommonGaloisOverfield := by
  intro hc hk k k' _ _ _ _
  have hQ : @IsGalois ℚ _ ℚ _ DivisionRing.toRatAlgebra := by
    have := IsGalois.self ℚ
    convert this
  obtain ⟨L₁, _, _, hG, -, ⟨i⟩, hr, hj⟩ := step hc hk ℚ k
  obtain ⟨L, _, _, hG', ⟨a⟩, ⟨b⟩, hr', hj'⟩ := step hc hk L₁ k'
  exact ⟨L, inferInstance, inferInstance, hG', ⟨a.comp i⟩, ⟨b⟩,
    fun h h' => hr' (hr inferInstance h) h', fun h h' => hj' (hj cjQ h) h'⟩

end GeneralLinearForms.Proofs₂.FieldFamilyClosure
