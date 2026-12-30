import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.BiproductTerms
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace ArtinGaloisProofs.DegreewiseRetract

variable {R : Type} [CommRing R] [HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ)]

theorem deg_retract2 {J : Type} [Fintype J] {M : Type} [AddCommGroup M] [Module R M]
    (C : J → CochainComplex (ModuleCat R) ℕ) (m : J → ℕ) (k : ℕ)
    (h : ∀ j, ∃ (s : (C j).X k →ₗ[R] (Fin (m j) → M)) (t : (Fin (m j) → M) →ₗ[R] (C j).X k),
      t ∘ₗ s = LinearMap.id) :
    ∃ (r : ℕ) (s : (⨁ C).X k →ₗ[R] (Fin r → M)) (t : (Fin r → M) →ₗ[R] (⨁ C).X k),
      t ∘ₗ s = LinearMap.id := by
  choose s t hst using h
  let E : (⨁ C).X k ≃ₗ[R] (∀ j, (C j).X k) := (ArtinGaloisProofs.f5lem5.degIso C k).toLinearEquiv
  let F : (∀ j, Fin (m j) → M) ≃ₗ[R] (Fin (Fintype.card (Σ j, Fin (m j))) → M) :=
    (LinearEquiv.piCurry R (fun _ _ => M)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft R M (Fintype.equivFin (Σ j, Fin (m j))).symm
  refine ⟨_, F.toLinearMap ∘ₗ (LinearMap.pi fun j => s j ∘ₗ LinearMap.proj j) ∘ₗ E.toLinearMap,
    E.symm.toLinearMap ∘ₗ (LinearMap.pi fun j => t j ∘ₗ LinearMap.proj j) ∘ₗ F.symm.toLinearMap, ?_⟩
  have key : ∀ j y, t j (s j y) = y := fun j y => LinearMap.congr_fun (hst j) y
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have : (LinearMap.pi fun j => t j ∘ₗ LinearMap.proj j) ((LinearMap.pi fun j => s j ∘ₗ LinearMap.proj j) (E x)) = E x := by
    funext j; simp [key]
  rw [this, LinearEquiv.symm_apply_apply, LinearMap.id_apply]

end ArtinGaloisProofs.DegreewiseRetract
