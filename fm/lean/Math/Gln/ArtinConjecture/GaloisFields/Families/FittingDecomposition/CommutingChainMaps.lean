import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.AbstractIdentity
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingPartsCommutingFamily

variable {R : Type} [CommRing R]

lemma hcomm {X : CochainComplex (ModuleCat R) ℕ} (φ ψ : X ⟶ X) (h : φ ≫ ψ = ψ ≫ φ) (i : ℕ) :
    Commute (HomologicalComplex.homologyMap φ i).hom (HomologicalComplex.homologyMap ψ i).hom := by
  unfold Commute SemiconjBy
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

end ArtinGaloisProofs.FittingPartsCommutingFamily
