import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.FamilyPropertiesProof
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Axis.ArchimedeanTypes
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Realisation.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Families
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble
theorem L.Fam.Partner.auxiliaryFamilyStatements_limit_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.auxiliaryFamilyStatements_holds _) := L.Nodes.moreF_of_partF Main.Partner.F_proof
theorem _root_.ArtinSoluble.L.Fam.Partner.moreF : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.auxiliaryFamilyStatements_holds _) := @_root_.ArtinSoluble.L.Fam.Partner.auxiliaryFamilyStatements_limit_proof

theorem L.Fix.LimitFormRealisation.auxiliaryFamilyStatements_realisation_proof : type_of% (@_root_.ArtinSoluble.L.Fix.LimitFormRealisation.auxiliaryFamilyStatements_holds_realisation _) := L.Nodes.moreF_of_partF Main.Partner.F_proof
theorem _root_.ArtinSoluble.L.Fix.LimitFormRealisation.auxiliaryFamilyStatements_realisation : type_of% (@_root_.ArtinSoluble.L.Fix.LimitFormRealisation.auxiliaryFamilyStatements_holds_realisation _) := @_root_.ArtinSoluble.L.Fix.LimitFormRealisation.auxiliaryFamilyStatements_realisation_proof

end ArtinSoluble
