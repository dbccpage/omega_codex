import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.LinearHomFunctor
import Gln.ForMathlib.Compatibility.MemLp
open CategoryTheory MonoidalCategory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HomComplexBarResolution
open IntegralDuality IntegralDuality.KerImHomotopyInvariance IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification

variable {Γ : Type} [Group Γ]

def vIso : vRep Γ PUnit ≅ Rep.trivial ℤ Γ ℤ where
  hom := Rep.ofHom ⟨(Finsupp.LinearEquiv.finsuppUnique ℤ ℤ PUnit).toLinearMap, fun g => by
    ext; simp [vRho]⟩
  inv := Rep.ofHom ⟨(Finsupp.LinearEquiv.finsuppUnique ℤ ℤ PUnit).symm.toLinearMap, fun g => by
    ext; simp [vRho]; skip⟩
  hom_inv_id := Rep.hom_ext (by ext y; simp)
  inv_hom_id := Rep.hom_ext (by ext y; simp)

def trivialTensorUnitIso : vRep Γ PUnit ⊗ Rep.trivial ℤ Γ ℤ ≅ Rep.trivial ℤ Γ ℤ := (ρ_ (vRep Γ PUnit)) ≪≫ vIso

def heZ (Fr : FiniteFreeGroupRingResolution Γ PUnit) : HomotopyEquiv (freeResolutionComplex Fr) (Rep.barComplex ℤ Γ) where
  hom := ProjectiveResolution.lift (trivialTensorUnitIso (Γ := Γ)).hom (permutationProjectiveResolution Fr) (Rep.barResolution ℤ Γ)
  inv := ProjectiveResolution.lift (trivialTensorUnitIso (Γ := Γ)).inv (Rep.barResolution ℤ Γ) (permutationProjectiveResolution Fr)
  homotopyHomInvId := (ProjectiveResolution.liftCompHomotopy _ _ _ (Rep.barResolution ℤ Γ) _).symm.trans <| by
    have h := ProjectiveResolution.liftIdHomotopy _ (permutationProjectiveResolution Fr)
    simp only [Iso.hom_inv_id]
    exact h
  homotopyInvHomId := (ProjectiveResolution.liftCompHomotopy _ _ _ (permutationProjectiveResolution Fr) _).symm.trans <| by
    have h := ProjectiveResolution.liftIdHomotopy _ (Rep.barResolution ℤ Γ)
    simp only [Iso.inv_hom_id]
    exact h

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)

theorem neg_one_pow_smul (k : ℕ) (v : M) : ((-1 : ℤ) ^ k) • v = ((-1 : R) ^ k) • v := by
  rw [← Int.cast_smul_eq_zsmul R]; push_cast; rfl

theorem freeLift_symm_apply_single {α : Type} (f : α → M) (a : α) (g : Γ) (c : ℤ) :
    ((Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ)).symm f).hom (Finsupp.single a (MonoidAlgebra.single g c)) =
      c • ρ g (f a) := by
  show Representation.freeLift (intRepresentation ρ) f (Finsupp.single a (MonoidAlgebra.single g c)) = _
  rw [Representation.freeLift_single_single]; rfl

def barIso : groupCohomology.inhomogeneousCochains (Rep.of ρ) ≅ cx ρ (Rep.barComplex ℤ Γ) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (eqv ρ (Fin i → Γ)).toModuleIso.symm) (by
    rintro i j (h : i + 1 = j)
    subst h
    rw [groupCohomology.inhomogeneousCochains.d_def]
    refine ModuleCat.hom_ext (LinearMap.ext fun (f : (Fin i → Γ) → M) => (eqv ρ _).injective ?_)
    change eqv ρ _ (((cx ρ (Rep.barComplex ℤ Γ)).d i (i + 1)).hom ((eqv ρ _).symm f)) =
      eqv ρ _ ((eqv ρ _).symm ((inhomogeneousCochains.d (Rep.of ρ) i).hom f))
    symm
    rw [LinearEquiv.apply_symm_apply]
    change _ = eqv ρ (Fin (i + 1) → Γ) ((Rep.barComplex ℤ Γ).d (i + 1) i ≫ (eqv ρ (Fin i → Γ)).symm f)
    rw [Rep.barComplex.d_def]
    funext x
    rw [inhomogeneousCochains.d_hom_apply]
    change _ = (Rep.barComplex.d ℤ Γ i ≫ (Rep.freeLiftLEquiv ℤ Γ (Fin i → Γ) (intRep₂ ρ)).symm f).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1))
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.barComplex.d_single, map_add, map_sum]
    erw [freeLift_symm_apply_single]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      erw [freeLift_symm_apply_single]
      rw [map_one, Module.End.one_apply, neg_one_pow_smul (R := R)])

end ArtinGaloisProofs.HomComplexBarResolution
