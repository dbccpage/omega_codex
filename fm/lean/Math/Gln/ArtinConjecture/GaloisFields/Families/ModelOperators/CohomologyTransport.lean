import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Operators
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.LeftHomology
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorEquivalence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section tr
variable {K : Type} [CommRing K] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}
  {dd : ∀ i, d (i + 1) * d i = 0} {X : CochainComplex (ModuleCat K) ℕ}

def eqv (G : X ⟶ toCC rk d dd) (i : ℕ) (hb : Function.Bijective (HomologicalComplex.homologyMap G i).hom) :
    MatrixComplexCohomology d i ≃ₗ[K] X.homology i :=
  (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i).trans (LinearEquiv.ofBijective _ hb).symm

theorem eqv_nat (G : X ⟶ toCC rk d dd) (i : ℕ) (hb : Function.Bijective (HomologicalComplex.homologyMap G i).hom)
    (m : X ⟶ X) (F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K) (hF : IsCM d d F) (h : toCC rk d dd ⟶ toCC rk d dd)
    (hFe : ∀ i (x : Fin (rk i) → K), (h.f i).hom x = F i *ᵥ x)
    (hc : HomologicalComplex.homologyMap (m ≫ G) i = HomologicalComplex.homologyMap (G ≫ h) i) (z : MatrixComplexCohomology d i) :
    eqv G i hb (cohomologyMapOfChainMap hF i z) = (HomologicalComplex.homologyMap m i).hom (eqv G i hb z) := by
  apply (LinearEquiv.ofBijective _ hb).injective
  have h1 := congrArg (fun q => q.hom ((LinearEquiv.ofBijective _ hb).symm (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z))) hc
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  simp only [eqv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.ofBijective_apply, h1]
  have h2 : (HomologicalComplex.homologyMap G i).hom ((LinearEquiv.ofBijective _ hb).symm
      (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z)) = ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z :=
    (LinearEquiv.ofBijective _ hb).apply_symm_apply _
  rw [h2, ArtinGaloisProofs.FiniteModelGluing.hmE_nat h F hF hFe]
end tr

end ArtinGaloisProofs.ModelOperatorEquivalence
