import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain Filter RamanujanSelberg InfinitePlace ComplexEmbedding
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyComplexConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldFamilies GeneralLinearForms

theorem exσ (k : Type) [Field k] [NumberField k] (h : HasUniformConjugation k) :
    ∃ σ : k ≃ₐ[ℚ] k, ∀ φ : k →+* ℂ, IsConj φ σ := by
  choose c hc using h
  let φ : k →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have inj := φ.injective
  let f : k →+* k :=
    { toFun := c
      map_one' := inj (by simp [hc])
      map_mul' := fun x y => inj (by simp [hc])
      map_zero' := inj (by simp [hc])
      map_add' := fun x y => inj (by simp [hc]) }
  have hff : f.toRatAlgHom.comp f.toRatAlgHom = AlgHom.id ℚ k := by
    ext x; exact inj (by simp [f, hc])
  refine ⟨AlgEquiv.ofAlgHom f.toRatAlgHom f.toRatAlgHom hff hff, fun ψ => ?_⟩
  ext x
  simp [f, hc]

theorem cm (k : Type) [Field k] [NumberField k] (σ : k ≃ₐ[ℚ] k) (hσ : ∀ φ : k →+* ℂ, IsConj φ σ)
    (h1 : σ ≠ 1) : IsCMField k := by
  let φ : k →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one (hσ φ) h1]
  have : IsTotallyComplex k := ⟨fun w => by
    rw [← not_isReal_iff_isComplex, ← mk_embedding w, isReal_mk_iff]
    exact (isConj_ne_one_iff (hσ _)).mp h1⟩
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := k)
    dsimp only
    rw [← mk_embedding W, comap_mk, isReal_mk_iff]
    ext1 x
    have hx : σ (x : k) = x := x.2 ⟨σ, Subgroup.mem_zpowers σ⟩
    have := (hσ W.embedding).eq (x : k)
    rw [hx] at this
    simpa using this.symm⟩
  have : Algebra.IsQuadraticExtension L k := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, hσ']⟩
  exact IsCMField.ofCMExtension L k

theorem main : NumberFieldPlaces.ComplexConjugationRules → ConjugationIffTotallyRealOrCM := by
  intro hh k _ _
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exσ k h
    by_cases h1 : σ = 1
    · left
      exact ⟨fun w => by
        rw [← mk_embedding w, isReal_mk_iff]
        exact isConj_one_iff.mp (h1 ▸ hσ _)⟩
    · right; exact cm k σ hσ h1
  · rintro (h | h)
    · intro x
      refine ⟨x, fun φ => ?_⟩
      have : IsTotallyReal k := h
      have := IsTotallyReal.complexEmbedding_isReal φ
      exact (RingHom.congr_fun this x).symm
    · exact (hh k k).1 h

end GeneralLinearForms.Proofs₂.FieldFamilyComplexConjugation
