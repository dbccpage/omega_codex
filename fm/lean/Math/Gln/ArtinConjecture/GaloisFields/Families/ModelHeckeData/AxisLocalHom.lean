import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
set_option autoImplicit false
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main

theorem axis_local {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}
    (M : G.Model Bz) : IsLocalHom M.Y.axis := by
  have : IsLocalHom ((Iwasawa.aug M.Y.O M.S.W).toRingHom.comp M.Y.axis) :=
    .of_surjective _ fun a => ⟨CrystallineBoundaryPoints.ofO M a, by simp [CrystallineBoundaryPoints.axis_ofO_eq_algebraMap]⟩
  exact isLocalHom_of_comp _ ((Iwasawa.aug M.Y.O M.S.W).toRingHom)

end ArtinGaloisProofs.HeckeAxisLocal
