import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm)
open NumberField IsDedekindDomain
noncomputable section
set_option autoImplicit false

def dn_Loc {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (D : Subgroup (AbsGaloisGroup₂ k)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ)))
    (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω), Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D = EmbeddingDecompositionGroup K ι

def dn_Inf (l : ℕ) [Fact l.Prime] : Prop := ∀ (k : Type) [Field k] [NumberField k]
  (v : HeightOneSpectrum (𝓞 k)) (D : Subgroup (AbsGaloisGroup₂ k)), dn_Loc v D → (l : 𝓞 k) ∉ v.asIdeal →
    ∃ σ ∈ D, ¬ IsOfFinOrder (chi l k σ)

def dn_Agr (l : ℕ) : Prop := ∀ (k : Type) [Field k] [NumberField k] (P : Set (HeightOneSpectrum (𝓞 k)))
  (D : HeightOneSpectrum (𝓞 k) → Subgroup (AbsGaloisGroup₂ k)), NumberField.Set.HasDirichletDensity P 1 →
  (∀ v ∈ P, dn_Loc v (D v)) → ∀ (σ : AbsGaloisGroup₂ k) (L : IntermediateField k (Kb k)), FiniteDimensional k L →
    IsGalois k L → ∃ v ∈ P, (l : 𝓞 k) ∉ v.asIdeal ∧ ∃ τ : AbsGaloisGroup₂ k, ∃ δ ∈ D v,
      ∀ z ∈ L, (τ * δ * τ⁻¹ * σ⁻¹) z = z

theorem dn_dens_of (l : ℕ) [Fact l.Prime] (hI : dn_Inf l) (hA : dn_Agr l) : DecompositionGroupsDensityOne l := by
  intro k _ _ P D hP hD
  have hL : ∀ v ∈ P, dn_Loc v (D v) := fun v hv => by
    obtain ⟨K, i1, i2, w, Ω, i3, i4, ι, h1, h2, h3⟩ := hD v hv
    exact ⟨K, i1, i2, w, Ω, i3, i4, ι, h1, h2, h3⟩
  refine ⟨cyclotomicCharacter.continuous l k (Kb k), Subgroup.normal_top, ?_, ?_⟩
  · intro σ _
    rw [mem_closure_iff_nhds_one]
    intro U hU
    rw [krullTopology_mem_nhds_one_iff_of_normal] at hU
    obtain ⟨E, hE, hN, hEU⟩ := hU
    have hG : IsGalois k E := isGalois_iff.2 ⟨inferInstance, hN⟩
    obtain ⟨v, hv, hl, τ, δ, hδ, h⟩ := hA k P D hP hL σ E hE hG
    refine ⟨τ * δ * τ⁻¹, ⟨D v, ⟨v, hv, hl, rfl⟩, τ, δ, hδ, rfl⟩, hEU ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have h' := h z hz
    rwa [← div_eq_mul_inv] at h'
  · rintro _ ⟨v, hv, hl, rfl⟩
    obtain ⟨σ, hσ, h⟩ := hI k v (D v) (hL v hv) hl
    exact ⟨σ, hσ, Subgroup.mem_top σ, h⟩

end
end AbsoluteGrothendieck.GenusZeroProLGluing
