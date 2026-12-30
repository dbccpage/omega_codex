import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.ResidueActionContinuity

noncomputable section
namespace PadicSections
namespace G

open scoped Topology

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  (B : ValuationSubring M) (r : B →+* T) (hrs : Function.Surjective r)
  (ρ : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T))
  (hLay : ∀ s : Finset M, ∃ E : IntermediateField F M, (∀ x ∈ s, x ∈ E) ∧
    (∀ σ : M ≃ₐ[F] M, (∀ b : B, (b : M) ∈ E → ρ σ (r b) = r b) → ∀ x ∈ E, σ x = x) ∧
    ∀ τ : T ≃ₐ[L] T, ∃ σ : M ≃ₐ[F] M, ∀ b : B, (b : M) ∈ E → ρ σ (r b) = τ (r b))

include hLay in
theorem residueAction_injective : Function.Injective ρ := by
  classical
  refine (injective_iff_map_eq_one ρ).2 fun σ hσ => AlgEquiv.ext fun x => ?_
  obtain ⟨E, hxE, hinj, -⟩ := hLay {x}
  exact hinj σ (fun b _ => by rw [hσ]; rfl) x (hxE x (Finset.mem_singleton_self x))

variable [Algebra.IsIntegral F M] [CompactSpace (M ≃ₐ[F] M)] [T2Space (T ≃ₐ[L] T)]
  (hfix : ∀ (σ : M ≃ₐ[F] M) (b : B), σ b = b → ρ σ (r b) = r b)

include hrs hLay hfix in
theorem residueAction_surjective : Function.Surjective ρ := by
  classical
  have hc := continuous_residueAction B r hrs ρ hfix
  have hcl : IsClosed (Set.range ρ) := (isCompact_range hc).isClosed
  intro τ
  suffices h : τ ∈ closure (Set.range ρ) by rwa [hcl.closure_eq] at h
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU1 : (fun g => τ * g) ⁻¹' U ∈ 𝓝 (1 : T ≃ₐ[L] T) :=
    (continuous_const_mul τ).continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨E', hE', hE'U⟩ := (krullTopology_mem_nhds_one_iff L T _).1 hU1
  obtain ⟨s, hs⟩ := exists_finset_fixed_mem_fixingSubgroup r hrs E'
  obtain ⟨E, hsE, -, hsurj⟩ := hLay (s.image (fun b : B => (b : M)))
  obtain ⟨σ, hσ⟩ := hsurj τ
  refine ⟨ρ σ, ?_, σ, rfl⟩
  have hg : τ⁻¹ * ρ σ ∈ E'.fixingSubgroup := hs _ fun b hb => by
    rw [AlgEquiv.mul_apply, hσ b (hsE _ (Finset.mem_image_of_mem _ hb))]
    exact τ.symm_apply_apply (r b)
  have h2 := hE'U hg
  simpa using h2

include hrs hLay hfix in
theorem exists_continuousMulEquiv_eq_residueAction : ∃ red : (M ≃ₐ[F] M) ≃ₜ* (T ≃ₐ[L] T), ∀ σ, red σ = ρ σ := by
  have hc := continuous_residueAction B r hrs ρ hfix
  let e := MulEquiv.ofBijective ρ
    ⟨residueAction_injective B r ρ hLay, residueAction_surjective B r hrs ρ hLay hfix⟩
  have hc' : Continuous e.toEquiv := hc
  exact ⟨{ e with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 hc').continuous_invFun }, fun _ => rfl⟩

end

end G
end PadicSections
