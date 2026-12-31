import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.FamiliesToModel
import Gln.ArtinConjecture.SolubleLayers.Complements.Main.HeckeModelHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Nodes
open Main
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {Bz : Z.Base J.p}

theorem _root_.ArtinSoluble.Main.Joint.F_R_hecke_proof : type_of% (@_root_.ArtinSoluble.Main.Joint.F_R_hecke_type _) := @hecke

theorem _root_.ArtinSoluble.Main.Joint.F_R_hecke : type_of% (@_root_.ArtinSoluble.Main.Joint.F_R_hecke_type _) := @_root_.ArtinSoluble.Main.Joint.F_R_hecke_proof

end ArtinSoluble.L.Nodes
