import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.FrobeniusDense
open NumberField Filter Topology AlgEquiv
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

theorem isFrobenius_conj {v : Place K} {σ : GaloisGroup K} (hσ : IsFrobenius v σ)
    (τ : GaloisGroup K) : IsFrobenius v (τ * σ * τ⁻¹) := by
  obtain ⟨Q, _, _, hσ⟩ := hσ
  have : SMulCommClass (GaloisGroup K) (𝓞 K) (𝓞 (AlgebraicClosure K)) :=
    ⟨fun g a x => map_smul (RingOfIntegers.mapAlgHom g) a x⟩
  refine ⟨τ • Q, inferInstance, inferInstance, fun x => ?_⟩
  simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul] using hσ (τ⁻¹ • x)

theorem eventually_notMem {L : Type} [Field L] [Algebra K L] {x : 𝓞 L} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ Q : Ideal (𝓞 L), Q.LiesOver v.asIdeal → x ∉ Q := by
  have : (Ideal.span {x}).under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot _ (by simpa using hx)
  filter_upwards [(Ideal.finite_factors this).eventually_cofinite_notMem] with v hv Q hQ h
  exact hv (Ideal.dvd_iff_le.2
    (hQ.over ▸ Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 h)))

theorem eventually_restrict_eq_one (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)] :
    ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → restrictNormalHom L σ = 1 := by
  have (g : L ≃ₐ[K] L) : ∀ᶠ v : Place K in cofinite, ∀ Q : Ideal (𝓞 L),
      Q.LiesOver v.asIdeal → (∀ x, g • x - x ∈ Q) → g = 1 := by
    by_cases h : ∀ x : 𝓞 L, g • x = x
    · have := IsGaloisGroup.faithful (G := L ≃ₐ[K] L) (𝓞 K) (B := 𝓞 L)
      exact .of_forall fun _ _ _ _ => eq_of_smul_eq_smul (α := 𝓞 L) (by simpa using h)
    obtain ⟨x, hx⟩ := not_forall.1 h
    exact (eventually_notMem (sub_ne_zero.2 hx)).mono fun v hv Q hQ h => (hv Q hQ (h x)).elim
  filter_upwards [eventually_all.2 this]
  rintro v hv σ ⟨Q, _, _, hσ⟩
  refine hv _ (Q.under (𝓞 L)) inferInstance fun x => ?_
  have : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure K)) (restrictNormalHom L σ • x) =
      σ • algebraMap _ _ x := RingOfIntegers.ext (σ.restrictNormal_commutes L x)
  simpa [this] using hσ (algebraMap _ _ x)

theorem dense_of_isConj {S : Set (Place K)}
    (hS : ∀ (G : Type) [Group G] [Fintype G] (p : GaloisGroup K →* G), Function.Surjective p →
      IsLocallyConstant p → (∀ᶠ v in cofinite, ∀ σ, IsInertia v σ → p σ = 1) →
      ∀ g, ∃ v ∈ S, ∃ φ, IsFrobenius v φ ∧ IsConj g (p φ)) :
    Dense {σ : GaloisGroup K | ∃ v ∈ S, IsFrobenius v σ} := by
  refine fun σ => mem_closure_iff_nhds.2 fun U hU => ?_
  rw [← map_mul_left_nhds_one, mem_map,
    InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hU
  obtain ⟨L, hL⟩ := hU
  have : NumberField L := .of_module_finite K L
  obtain ⟨v, hv, φ, hφ, hc⟩ := hS _ (restrictNormalHom L) (restrictNormalHom_surjective _)
    ((IsLocallyConstant.iff_continuous _).2 (InfiniteGalois.restrictNormalHom_continuous _))
    (eventually_restrict_eq_one L) (restrictNormalHom L σ)
  obtain ⟨h, hh⟩ := isConj_iff.1 hc.symm
  obtain ⟨τ, rfl⟩ := restrictNormalHom_surjective (AlgebraicClosure K) h
  refine ⟨τ * φ * τ⁻¹, ?_, v, hv, isFrobenius_conj hφ τ⟩
  have : σ⁻¹ * (τ * φ * τ⁻¹) ∈ L.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, hh, inv_mul_cancel]
  simpa using hL this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.FrobeniusDense
