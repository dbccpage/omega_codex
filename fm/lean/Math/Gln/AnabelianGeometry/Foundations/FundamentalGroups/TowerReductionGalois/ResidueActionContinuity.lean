import Mathlib

noncomputable section
namespace PadicSections
namespace G

open scoped Topology

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  {R : Type} [CommRing R] (r : R →+* T) (hrs : Function.Surjective r)

include hrs in
theorem exists_finset_fixed_mem_fixingSubgroup (E : IntermediateField L T) [FiniteDimensional L E] :
    ∃ s : Finset R, ∀ g : T ≃ₐ[L] T, (∀ b ∈ s, g (r b) = r b) → g ∈ E.fixingSubgroup := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_fg_toSubalgebra E
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite L E))))
  refine ⟨t.image (Function.surjInv hrs), fun g hg => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff, ← ht]
  intro x hx
  have := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff L (S := (t : Set T)) g).2
  refine this ?_ x hx
  intro y hy
  have h1 := hg (Function.surjInv hrs y) (Finset.mem_image_of_mem _ hy)
  rw [Function.surjInv_eq hrs y] at h1
  exact h1

end

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  (B : ValuationSubring M) (r : B →+* T) (hrs : Function.Surjective r)
  [Algebra.IsIntegral F M] (ρ : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T))
  (hfix : ∀ (σ : M ≃ₐ[F] M) (b : B), σ b = b → ρ σ (r b) = r b)

include hrs hfix in
theorem continuous_residueAction : Continuous ρ := by
  classical
  refine continuous_of_continuousAt_one ρ ?_
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L T U).1 hU
  obtain ⟨s, hs⟩ := exists_finset_fixed_mem_fixingSubgroup r hrs E
  let V : Set (M ≃ₐ[F] M) := ⋂ b ∈ s, (MulAction.stabilizer (M ≃ₐ[F] M) (b : M) : Set _)
  have hV : IsOpen V := isOpen_biInter_finset fun b _ => stabilizer_isOpen_of_isIntegral (b : M)
  have h1 : (1 : M ≃ₐ[F] M) ∈ V := by
    simp only [V, Set.mem_iInter]
    intro b _
    exact (MulAction.stabilizer (M ≃ₐ[F] M) (b : M)).one_mem
  refine Filter.mem_map.2 (Filter.mem_of_superset (hV.mem_nhds h1) fun σ hσ => hEU (hs _ fun b hb => ?_))
  apply hfix
  have := Set.mem_iInter₂.1 hσ b hb
  exact this

end

end G
end PadicSections
