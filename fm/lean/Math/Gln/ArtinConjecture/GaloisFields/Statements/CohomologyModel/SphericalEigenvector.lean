import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def HarmonicCochainIsEigenvector : Prop := ∀ {B : Base} (D : Datum B) U Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ), Lev D U Uw S →
  ∀ y ∈ X3 M i, ∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = thA D M.S0 (M.n + 1) A t • y
def ClassMapOfSphericalEigen : Prop := HarmonicCochainIsEigenvector → C2a
end ArtinGalois.HarmonicCochainModel
