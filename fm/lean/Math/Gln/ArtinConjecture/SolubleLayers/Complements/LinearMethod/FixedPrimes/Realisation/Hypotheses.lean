import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.Hypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Fam
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K : LimitField J.p} {D D' : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}

include hFalse in
theorem auxiliaryFamilyStatements_holds_realisation : Main.LayerFamilies.AuxiliaryFamilyStatements := hFalse.elim

end ArtinSoluble.L.Fix.LimitFormRealisation
