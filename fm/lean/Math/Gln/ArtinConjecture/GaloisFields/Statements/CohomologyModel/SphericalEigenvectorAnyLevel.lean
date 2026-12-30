import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.SphericalEigenvector
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def HarmonicCochainIsEigenvectorAnyLevel : Prop := ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ),
  ∀ y ∈ X3 M i, ∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = thA D M.S0 (M.n + 1) A t • y
def ClassMapOfSphericalEigenAnyLevel : Prop := HarmonicCochainIsEigenvectorAnyLevel → C2a
end ArtinGalois.HarmonicCochainModel
