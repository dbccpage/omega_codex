import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.SummandComplex
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sum3n
open ArtinGalois.Fam

section comm
variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [CommRing R] [Linear R C] {X : C}
omit [Preadditive C] in
theorem comm_id (f : X ⟶ X) : f ≫ 𝟙 X = 𝟙 X ≫ f := by simp


theorem comm_lin {f g h : X ⟶ X} (a b : R) (hg : f ≫ g = g ≫ f) (hh : f ≫ h = h ≫ f) :
    f ≫ (a • g - b • h) = (a • g - b • h) ≫ f := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, hg, hh]

end comm

end ArtinGaloisProofs.sum3n
