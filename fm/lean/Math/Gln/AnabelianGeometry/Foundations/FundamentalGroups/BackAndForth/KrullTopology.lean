import Mathlib

noncomputable section

namespace PadicSections
namespace G

open scoped Topology

variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem fixing_finset_mem_nhds_one (s : Finset M) (hs : ∀ x ∈ s, IsAlgebraic K x) :
    {σ : M ≃ₐ[K] M | ∀ x ∈ s, σ x = x} ∈ 𝓝 (1 : M ≃ₐ[K] M) := by
  rw [krullTopology_mem_nhds_one_iff]
  have : Finite (s : Set M) := s.finite_toSet
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (s : Set M)) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  refine ⟨_, hfd, fun σ hσ x hx => ?_⟩
  have := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ x
    (IntermediateField.subset_adjoin K _ hx)
  simpa [AlgEquiv.smul_def] using this

theorem exists_fixing_finset_subset_of_mem_nhds_one (N : Set (M ≃ₐ[K] M)) (hN : N ∈ 𝓝 (1 : M ≃ₐ[K] M)) :
    ∃ s : Finset M, {σ : M ≃ₐ[K] M | ∀ x ∈ s, σ x = x} ⊆ N := by
  classical
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K M N).1 hN
  let b := Module.finBasis K E
  refine ⟨Finset.univ.image fun i => (b i : M), fun σ hσ => hsub ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (σ.toAlgHom.toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap := by
    refine b.ext fun i => ?_
    simpa using hσ (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have := LinearMap.congr_fun hlin ⟨x, hx⟩
  simpa [AlgEquiv.smul_def] using this

variable {K' M' : Type} [Field K'] [Field M'] [Algebra K' M']

theorem continuous_of_fixing_finset (φ : (M ≃ₐ[K] M) →* (M' ≃ₐ[K'] M')) [Algebra.IsAlgebraic K M]
    (h : ∀ x' : M', ∃ s : Finset M, ∀ σ : M ≃ₐ[K] M, (∀ x ∈ s, σ x = x) → φ σ x' = x') :
    Continuous φ := by
  classical
  refine continuous_of_continuousAt_one φ ?_
  intro N hN
  rw [map_one] at hN
  obtain ⟨s', hs'⟩ := exists_fixing_finset_subset_of_mem_nhds_one N hN
  choose t ht using h
  rw [Filter.mem_map]
  refine Filter.mem_of_superset
    (fixing_finset_mem_nhds_one (s'.biUnion t) fun x _ => Algebra.IsAlgebraic.isAlgebraic x) ?_
  intro σ hσ
  apply hs'
  intro x' hx'
  exact ht x' σ fun x hx => hσ x (Finset.mem_biUnion.2 ⟨x', hx', hx⟩)

theorem exists_fixing_finset_of_continuous (φ : (M ≃ₐ[K] M) →* (M' ≃ₐ[K'] M')) (hφ : Continuous φ) (x' : M')
    (hx' : IsAlgebraic K' x') :
    ∃ s : Finset M, ∀ σ : M ≃ₐ[K] M, (∀ x ∈ s, σ x = x) → φ σ x' = x' := by
  have h1 := fixing_finset_mem_nhds_one (K := K') ({x'} : Finset M') (by simpa using hx')
  have h2 : φ ⁻¹' {σ : M' ≃ₐ[K'] M' | ∀ x ∈ ({x'} : Finset M'), σ x = x} ∈ 𝓝 (1 : M ≃ₐ[K] M) :=
    hφ.continuousAt.preimage_mem_nhds (by rw [map_one]; exact h1)
  obtain ⟨s, hs⟩ := exists_fixing_finset_subset_of_mem_nhds_one _ h2
  exact ⟨s, fun σ hσ => hs hσ x' (Finset.mem_singleton_self x')⟩

end G
end PadicSections

end
