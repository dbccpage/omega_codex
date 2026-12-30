import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.GaloisSystems
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.Bundles
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.RepresentationLaws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

variable {M} in
theorem Slices.imports (s : M.Slices) (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source B) (hV : (𝔰.values M.setting.basic).Laws) :
    Rep.Imports (X := s.X) fun t b => ((M.whole hF hV t b).map s.cut.f).sys := by
  have i := Fam.Source.input (D := M.setting) 𝔰
  obtain ⟨Y, ⟨h⟩⟩ := s.bundles hF h2 𝔰 hV
  exact ⟨s.repLaws hF i (s.heckeLaws h2) (M.isGalois_cut hF i 𝔰.isStd s.cut), Y, _, h, fun _ _ => Rep.Whole.shears _⟩

end ArtinSoluble.L.Model
