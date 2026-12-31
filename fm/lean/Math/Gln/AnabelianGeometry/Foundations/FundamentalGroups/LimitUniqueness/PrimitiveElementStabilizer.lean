import Mathlib

namespace PadicSections
namespace G
namespace FixedElementMembership

open Polynomial IntermediateField

theorem mem_of_fix {F A : Type} [Field F] [Field A] [Algebra F A] (T : IntermediateField F A)
    [IsGalois F T] (Hs : Subgroup (T ≃ₐ[F] T)) (hH : IsClosed (Hs : Set (T ≃ₐ[F] T)))
    (d : ℕ) [FiniteDimensional F (fixedField Hs)]
    (hd : Module.finrank F (fixedField Hs) = d)
    (θ : T) (hθ : θ ∈ fixedField Hs)
    (σ : Fin d → (T ≃ₐ[F] T)) (hσ : Function.Injective fun k => σ k θ)
    (δ : T ≃ₐ[F] T) (hδ : δ θ = θ) : δ ∈ Hs := by
  classical
  have hint : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hle : F⟮θ⟯ ≤ fixedField Hs := adjoin_simple_le_iff.mpr hθ
  have hdeg : d ≤ (minpoly F θ).natDegree := by
    have hsub : Finset.univ.image (fun k => σ k θ) ⊆ ((minpoly F θ).aroots T).toFinset := by
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      rw [show (σ k θ) = (σ k : T →ₐ[F] T) θ from rfl, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin] at h1
    calc d ≤ _ := h1
      _ ≤ ((minpoly F θ).aroots T).card := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F θ).map (algebraMap F T)).natDegree := Polynomial.card_roots' _
      _ = (minpoly F θ).natDegree := Polynomial.natDegree_map _
  have heq : F⟮θ⟯ = fixedField Hs := by
    apply eq_of_le_of_finrank_le hle
    rw [hd, adjoin.finrank hint]
    exact hdeg
  have hfix : F⟮θ⟯ ≤ fixedField (Subgroup.zpowers δ) := by
    apply adjoin_simple_le_iff.mpr
    rw [mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hst : δ ∈ MulAction.stabilizer (T ≃ₐ[F] T) θ := hδ
    exact (MulAction.stabilizer (T ≃ₐ[F] T) θ).zpow_mem hst n
  have hmem : δ ∈ (fixedField Hs).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [← heq] at hy
    have := (mem_fixedField_iff _ _).mp (hfix hy) δ (Subgroup.mem_zpowers δ)
    exact this
  rw [InfiniteGalois.fixingSubgroup_fixedField ⟨Hs, hH⟩] at hmem
  exact hmem

end FixedElementMembership
end G
end PadicSections
