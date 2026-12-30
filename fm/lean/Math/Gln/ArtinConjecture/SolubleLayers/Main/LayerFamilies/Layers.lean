import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.CoherentFamilies
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.LayerLemmas
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

def LayerGroundFields.levelRight {D D' : Datum B} (L : DatumLiesOver D D') (nn hnn) : DatumLiesOver D (D'.lv nn hnn) := { L with }
def LayerGroundFields.levelLeft {D D' : Datum B} (L : DatumLiesOver D D') (nn hnn) : DatumLiesOver (D.lv nn hnn) D' := { L with }

end ArtinSoluble.Main.LayerFamilies
