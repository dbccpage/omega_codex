import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.ScalarAction
set_option autoImplicit false
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.IntegralCochainIdentification
variable {Γ : Type} [Group Γ] {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)

def freeHomLinearEquiv (X : Type) : (Rep.free ℤ Γ X ⟶ intRep₂ ρ) ≃ₗ[R] (X → M) :=
  { (Rep.freeLiftLEquiv ℤ Γ X (intRep₂ ρ)).toAddEquiv with
    map_smul' := fun _ _ => rfl }

theorem dRZ (i : ℕ) (f : (Fin i → Γ) → M) :
    (inhomogeneousCochains.d (Rep.of ρ) i).hom f = (inhomogeneousCochains.d (intRep₂ ρ) i).hom f := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (neg_pow_smul _ _).symm

theorem inhomogeneous_d_eq_barComplex_d (i : ℕ) (f : (Fin i → Γ) → M) :
    (inhomogeneousCochains.d (intRep₂ ρ) i).hom f =
      freeHomLinearEquiv ρ (Fin (i + 1) → Γ) ((Rep.barComplex ℤ Γ).d (i + 1) i ≫ (freeHomLinearEquiv ρ (Fin i → Γ)).symm f) := by
  rw [inhomogeneousCochains.d_eq]
  rfl

def isoBar : groupCohomology.inhomogeneousCochains (Rep.of ρ) ≅ homCochainComplex ρ (Rep.barComplex ℤ Γ) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (freeHomLinearEquiv ρ (Fin i → Γ)).toModuleIso.symm) (by
    rintro i j (rfl : i + 1 = j)
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    apply (freeHomLinearEquiv ρ (Fin (i + 1) → Γ)).injective
    change freeHomLinearEquiv ρ (Fin (i + 1) → Γ) ((Rep.barComplex ℤ Γ).d (i + 1) i ≫ (freeHomLinearEquiv ρ (Fin i → Γ)).symm f) =
      freeHomLinearEquiv ρ (Fin (i + 1) → Γ) ((freeHomLinearEquiv ρ (Fin (i + 1) → Γ)).symm
        (((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d i (i + 1)).hom f))
    rw [LinearEquiv.apply_symm_apply, groupCohomology.inhomogeneousCochains.d_def, dRZ, inhomogeneous_d_eq_barComplex_d])

end ArtinGaloisProofs.HomComplexMatrixModel
