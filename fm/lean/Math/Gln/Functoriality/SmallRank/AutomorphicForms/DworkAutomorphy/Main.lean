import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.AutomorphyTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02

namespace DworkFamily
open PolarisedDeformation

theorem automorphy_change_of_prime (X : PolarisedDeformation.ChainHypotheses) (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) : PrimeSwitch :=
  have gl : BaseChangeAndInduction.Glob := X.S.glob
  have seed : T.FermatFibreInducedAutomorphy := T.fermatFibreInducedAutomorphy_of_laws (da.aiT X.S.sp) X.S.baseChangeExists_holds X.attachedProperties_of_chain X.S.up K.ch K.sim X.S.lo gl
    (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s8 : T.DworkFibreAutomorphicOverTower := T.dworkFibreAutomorphicOverTower_of_laws T.ju T.grothendieckQuasiUnipotence_holds seed (T.inducedRepIrreducibleAdequate_of_adequacy H.adequate₂) (T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) T.cliff
    (l2_main X.R.sys2 X.R.rw X.R.flirr X.R.ia) flMain X.attachedProperties_of_chain X.S.lo X.gt X.galoisCompatibilityAwayFromEll₂ K.tyIrr K.sim PadicHodge.laws'
  swK X s8 hU hD

end DworkFamily
