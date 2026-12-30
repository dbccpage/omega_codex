import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Slice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SliceTower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
namespace ArtinSoluble.L.Model
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (hF : Main.FamilyTheorems)

instance (s : M.Slices) : CA.IsCNL s.X₀.Λ := {}

theorem Slices.comp_eq (s : M.Slices) : s.cut₀.f.comp M.eW.symm.toRingHom = s.e.toRingHom.comp s.Sl.s :=
  RingHom.ext fun t => (s.e_s _).symm.trans (congrArg s.e (congrArg s.Sl.s (M.eW.apply_symm_apply t)))

end ArtinSoluble.L.Model
