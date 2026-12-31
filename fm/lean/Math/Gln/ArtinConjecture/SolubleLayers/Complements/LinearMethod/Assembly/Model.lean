import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.FamiliesToModel
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Hypotheses02
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.Main.HeckeModelHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Nodes
open Main
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {Bz : Z.Base J.p}

theorem _root_.ArtinSoluble.L.Fix.model_at_proof : type_of% (@_root_.ArtinSoluble.L.Fix.model_at_type _) := fun hF hB _ hS => Nodes.model_at PatchedFamilies.FamilyThroughAnchor.famF Fam.Partner.moreF.ins hF hB hS
theorem _root_.ArtinSoluble.L.Fix.model_at : type_of% (@_root_.ArtinSoluble.L.Fix.model_at_type _) := @_root_.ArtinSoluble.L.Fix.model_at_proof

theorem _root_.ArtinSoluble.Main.Joint.F_R_model_proof : type_of% (@_root_.ArtinSoluble.Main.Joint.F_R_model_type _) := fun hF hB _ hS => (Fix.model_at_proof hF hB hS).nonempty
theorem _root_.ArtinSoluble.Main.Joint.F_R_model : type_of% (@_root_.ArtinSoluble.Main.Joint.F_R_model_type _) := @_root_.ArtinSoluble.Main.Joint.F_R_model_proof

end ArtinSoluble.L.Nodes
