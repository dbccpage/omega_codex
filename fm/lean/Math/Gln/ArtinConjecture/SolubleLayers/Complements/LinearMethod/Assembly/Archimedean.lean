import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.InfinitesimalParameter
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Axis.ArchimedeanTypes
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.Fam.Partner.arch_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.arch_type _) := Nodes.arch_of Nodes.infPar
theorem _root_.ArtinSoluble.L.Fam.Partner.arch : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.arch_type _) := @_root_.ArtinSoluble.L.Fam.Partner.arch_proof

end ArtinSoluble
