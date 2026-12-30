import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
namespace AutomorphicRepresentationsGL
theorem galoisRepresentationFacts_of_weilGroupTheorems (W : WeilGroupTheorems) (B : Bas) (G : GlobP0) : GaloisRepresentationFacts where
  bn := GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev W.cheb
  cliff := GaloisRepresentationBasics.cliff
  lat := GaloisRepresentationBasics.lat
  cmf := GaloisRepresentationBasics.cmf
  pol := GaloisRepresentationBasics.pol'
  fr := GaloisRepresentationBasics.frOps
  satGal := GaloisRepresentationBasics.satGal B G
  satSMO := GaloisRepresentationBasics.satSMO B G
  parOps := GaloisRepresentationBasics.parOps B G
  satOps := GaloisRepresentationBasics.satOps W B G
  wtOps := GaloisRepresentationBasics.wtOps B
end AutomorphicRepresentationsGL
