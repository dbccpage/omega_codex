import Mathlib
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace ArtinGaloisProofs.f5lem5

variable {R : Type} [CommRing R] [HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ)]

noncomputable def degIso {J : Type} [Fintype J] (C : J → CochainComplex (ModuleCat R) ℕ) (k : ℕ) :
    (⨁ C).X k ≅ ModuleCat.of R (∀ j, (C j).X k) :=
  (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) k).mapBiproduct C ≪≫
    ModuleCat.biproductIsoPi _

theorem deg_retract {J : Type} [Fintype J] {M : Type} [AddCommGroup M] [Module R M]
    (C : J → CochainComplex (ModuleCat R) ℕ) (m : J → ℕ) (k : ℕ)
    (h : ∀ j, Nonempty ((C j).X k ≅ ModuleCat.of R (Fin (m j) → M))) :
    ∃ (r : ℕ) (s : (⨁ C).X k →ₗ[R] (Fin r → M)) (t : (Fin r → M) →ₗ[R] (⨁ C).X k),
      t ∘ₗ s = LinearMap.id := by
  let E : (⨁ C).X k ≃ₗ[R] (Fin (Fintype.card (Σ j, Fin (m j))) → M) :=
    (degIso C k).toLinearEquiv ≪≫ₗ
      LinearEquiv.piCongrRight (fun j => (h j).some.toLinearEquiv) ≪≫ₗ
      (LinearEquiv.piCurry R (fun _ _ => M)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft R M (Fintype.equivFin (Σ j, Fin (m j))).symm
  exact ⟨_, E.toLinearMap, E.symm.toLinearMap, by ext x; simp⟩

theorem deg_zero {J : Type} [Fintype J] (C : J → CochainComplex (ModuleCat R) ℕ) (k : ℕ)
    (h : ∀ j, IsZero ((C j).X k)) : IsZero ((⨁ C).X k) := by
  refine IsZero.of_iso ?_ (degIso C k)
  rw [ModuleCat.isZero_iff_subsingleton]
  have : ∀ j, Subsingleton ((C j).X k) := fun j => ModuleCat.isZero_iff_subsingleton.mp (h j)
  infer_instance

end ArtinGaloisProofs.f5lem5
