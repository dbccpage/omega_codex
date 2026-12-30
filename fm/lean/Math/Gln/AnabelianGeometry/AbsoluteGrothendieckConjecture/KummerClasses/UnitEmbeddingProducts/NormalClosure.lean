import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField

variable (k : Type) [Field k] [NumberField k]

noncomputable abbrev complexNormalClosure : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ k ℂ

instance instNumberFieldComplexNormalClosure : NumberField (complexNormalClosure k) := {}

variable {k}

noncomputable def embeddingToNormalClosure (τ : k →+* ℂ) : k →+* complexNormalClosure k :=
  τ.codRestrict (complexNormalClosure k) fun x =>
    AlgHom.fieldRange_le_normalClosure τ.toRatAlgHom (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

theorem coe_embeddingToNormalClosure_apply (τ : k →+* ℂ) (x : k) : ((embeddingToNormalClosure τ x : complexNormalClosure k) : ℂ) = τ x := rfl

theorem prod_embeddingToNormalClosure_pow_eq_one {e : ℕ} (Φ : Fin e → (k →+* ℂ)) (W : ℕ) (x : k)
    (h : (∏ s, Φ s x) ^ W = 1) : (∏ s, embeddingToNormalClosure (Φ s) x) ^ W = 1 := by
  apply (algebraMap (complexNormalClosure k) ℂ).injective
  simp only [map_pow, map_prod, map_one, IntermediateField.algebraMap_apply, coe_embeddingToNormalClosure_apply]
  exact h

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
