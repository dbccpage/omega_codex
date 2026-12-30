import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open Matrix

theorem isSubquotient_extend_of_surjective {K : Type} [Field K] [NumberField K] {ℓ n N : ℕ}
    [Fact ℓ.Prime] {ρ : GaloisGroup K →ₜ* GL (Fin n) ℚ_[ℓ]} {ρ' : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]}
    (q : (Fin N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]) (hq : Function.Surjective q)
    (h : ∀ σ x, q ((ρ' σ).val *ᵥ x) = (ρ σ).val *ᵥ q x) : IsSubquotient (extend ρ) (extend ρ') := by
  obtain ⟨Q, rfl⟩ := toLin'.surjective q
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 hq
  refine ⟨⊤, toLin' (Q.map (algebraMap _ _)), fun _ _ _ => trivial, ?_, fun σ x _ => ?_⟩
  · rw [Submodule.map_top, LinearMap.range_eq_top]
    exact mulVec_surjective_iff_exists_right_inverse.2
      ⟨S.map (algebraMap _ _), by simp [← Matrix.map_mul, hS]⟩
  · have : Q * (ρ' σ).val = (ρ σ).val * Q := ext_iff_mulVec.2 (by simpa using h σ)
    simp only [toLin'_apply, extend_apply, matrixOver, mulVec_mulVec, ← Matrix.map_mul, this]

variable {K : Type} [Field K] {X : Extension K} {Y Y' : X.Level}

private theorem exists_hom_of_le (h : Y'.R ≤ Y.R) : ∃ f : GaloisGroup Y'.L →ₜ* GaloisGroup Y.L,
    ∀ r : Y'.R, f (Y'.proj r) = Y.proj ⟨r, h r.2⟩ := by
  let g : Y'.R →* GaloisGroup Y.L := Y.proj.comp (Subgroup.inclusion h)
  let f := Y'.proj.liftOfSurjective Y'.surjective
    ⟨g, fun r hr => (Y.mem_ker_proj ⟨r, h r.2⟩).2 ((Y'.mem_ker_proj r).1 hr)⟩
  have hf (r) : f (Y'.proj r) = g r := MonoidHom.liftOfRightInverse_comp_apply ..
  have : CompactSpace Y'.R := Y'.toExtension.compact
  have hq := Y'.continuous_proj.isClosedMap.isQuotientMap Y'.continuous_proj Y'.surjective
  exact ⟨⟨f, hq.continuous_iff.2 <|
    (Y.continuous_proj.comp (continuous_inclusion h)).congr fun r => (hf r).symm⟩, hf⟩

theorem isAbelian_layer_of_le (h : AbelianSubquotient) (h' : AbelianDescent) {ℓ : ℕ} [Fact ℓ.Prime]
    (V : Y.Layer ℓ) (V' : Y'.Layer ℓ) (hR : Y'.R ≤ Y.R) (hV : IsAbelian V'.ρ) : IsAbelian V.ρ := by
  obtain ⟨f, hf⟩ := exists_hom_of_le hR
  obtain ⟨q, hq, -, -, hρ⟩ := V.exists_surjection V' hR
  have hs : IsSubquotient (extend (V.ρ.comp f)) (extend V'.ρ) :=
    isSubquotient_extend_of_surjective q hq <| Y'.surjective.forall.2 fun r x => by
      rw [hρ, ← hf]
      rfl
  refine h' Y.L Y'.L ℓ V.N (Y'.τ.trans Y.τ.symm).toRingEquiv f (extend V.ρ)
    (Y'.surjective.forall.2 fun r x => Y.τ.injective ?_) (h _ _ _ _ _ _ hs hV)
  simp [hf, Y.proj_apply, Y'.proj_apply]

theorem abelianOfBasis (h : AbelianSubquotient) (h' : AbelianDescent) : Step.AbelianOfBasis := by
  intro K _ _ X ℓ _ _ hX Y V
  obtain ⟨Y', V', hR, hV⟩ := hX Y.R
  exact isAbelian_layer_of_le h h' V V' hR hV

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
