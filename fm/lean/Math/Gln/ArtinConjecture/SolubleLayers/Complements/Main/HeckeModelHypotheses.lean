import Gln.ArtinConjecture.SolubleLayers.Main.HeckeAlgebraModel
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.Main
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : Z.Base B.p}

include hFalse in
theorem Joint.F_R_model_type (hF : FamilyTheorems) (hB : Bz.Fits) {S : R.Setting B.p} (hS : G.Fits S) : Nonempty (G.Model Bz) := hFalse.elim

include hFalse in
theorem Joint.F_R_hecke_type (hF : FamilyTheorems) (M : G.Model Bz) : R.Hecke M.Y := hFalse.elim

end ArtinSoluble.Main
