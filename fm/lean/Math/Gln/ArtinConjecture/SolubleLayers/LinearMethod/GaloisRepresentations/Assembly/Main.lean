import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.Bundles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Family
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.SliceRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.HeckeLaws
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Reflection
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RepresentationExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.SelmerDeterminants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Standard
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Statement
namespace ArtinSoluble.L.Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

theorem isDet {ρ} (hρ : R.IsRho M.Y ρ) :
    Rep.IsDet (D := M.setting) (ρ.map (algebraMap _ M.Y.𝕋W)) fun w => (M.Y.H w).map (algebraMap _ _) := Cut.isDet (D := M.setting) hρ _

variable {M} in
theorem Slices.heckeLaws (s : M.Slices) (h2 : Main.PartB2 Δ) : Rep.HeckeLaws s.X :=
  Cut.heckeLaws (D := M.setting) s.cut M.hecke (Fix.exists_refl h2 M.fits)

end ArtinSoluble.L.Model
