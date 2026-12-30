import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RepresentationExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.HeckeModel
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Model
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L
open Main
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bl : Base B.p}

theorem given (hF : FamilyTheorems) (h2 : PartB2 Δ) (hL : Linear Δ.d8) (hB : Bl.IsOf Δ) : Given Δ c Bl := by
  refine ⟨hF, hL, hB, fun G => ?_⟩
  obtain ⟨S, hS⟩ := Joint.B_R h2 G
  obtain ⟨M⟩ := Joint.F_R_model hF hB.fits hS
  exact (exists_model h2 hL hB M (Joint.F_R_hecke hF M)).nonempty

end ArtinSoluble.L
