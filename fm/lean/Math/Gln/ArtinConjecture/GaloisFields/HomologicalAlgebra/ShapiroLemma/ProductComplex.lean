import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.Homotopy
import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.BiproductDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma
open ArtinGalois.Fam ArtinGaloisProofs.ShapiroCochainLevel

section pi
variable {R : Type} [CommRing R] {r : ℕ} (K : Fin r → CochainComplex (ModuleCat R) ℕ)

def projP (i : Fin r) : PiCochainComplex K ⟶ K i where
  f q := ModuleCat.ofHom (LinearMap.proj i)
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun y => rfl)

def piCochainLift {C : CochainComplex (ModuleCat R) ℕ} (φ : ∀ i, C ⟶ K i) : C ⟶ PiCochainComplex K where
  f q := ModuleCat.ofHom (LinearMap.pi fun i => ((φ i).f q).hom)
  comm' p q _ := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => by
    have := congrArg (fun m => m.hom y) ((φ i).comm p q)
    exact this)

lemma piCochainLift_comp_proj {C : CochainComplex (ModuleCat R) ℕ} (φ : ∀ i, C ⟶ K i) (i : Fin r) :
    piCochainLift K φ ≫ projP K i = φ i := by
  ext q : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun y => rfl)

lemma hom_ext_P {C : CochainComplex (ModuleCat R) ℕ} (f f' : C ⟶ PiCochainComplex K)
    (h : ∀ i, f ≫ projP K i = f' ≫ projP K i) : f = f' := by
  ext q : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
  exact congrArg (fun m => (m.f q).hom y) (h i)

end pi

end ArtinGaloisProofs.ShapiroLemma
