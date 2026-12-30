import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.HodgeTateWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.LevelCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ChangeOfWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KhareWintenberger
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.LocalJacquetLanglands
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts

namespace DworkFamily
open PolarisedDeformation

theorem swK (X : PolarisedDeformation.ChainHypotheses) (s8 : T.DworkFibreAutomorphicOverTower) (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) : PrimeSwitch :=
  have gl : BaseChangeAndInduction.Glob := X.S.glob
  have jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer := SimpleTraceFormula.localJacquetLanglandsTransfer_of X.S.smo gl
  have sg : AutomorphicTensorProduct.UnitaryCuspSmallCentres := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global gl X.S.exp
  have up : K.Up := X.S.up
  have lo : K.Lo := X.S.lo
  have bc : K.BaseChangeSupercuspidalSplit := X.S.baseChangeSupercuspidalSplit_holds
  have hCg : T.AutomorphicCongruenceSplitPlaces := T.cg1' hU hD jl lo gl flMain sg
  have hW : T.W2' := T.w2' hU hD jl lo gl flMain sg
  have hHt : DivisionPlaceModulus.AutomorphicTwistModulus := DivisionPlaceModulus.automorphicTwistModulus_of_hypotheses flMain bc X.attachedProperties_of_chain up lo X.galoisCompatibilityAwayFromEll₂ X.gt K.sim X.fill X.ind H.shp H.adequate₂ H.imUp
    (l1_main X.R.sys1 X.R.rw)
  have hHs : T.HsG := T.hsG_of flMain bc X.attachedProperties_of_chain up lo X.galoisCompatibilityAwayFromEll₂ X.gt K.sim X.fill X.ind H.shp H.adequate₂ H.imUp X.uninducing_holds
    (l1r_of_minimalTaylorWilesSystem X.R.sys1 X.R.rw) hHt
  have hTw : T.WeightZeroCharTwist := T.tw_of gl K.ch lo (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s9 : T.PrimeSwitchAtP := T.primeSwitchAtP_of_hypotheses hCg hW hHs hTw flMain X.S.kill bc X.attachedProperties_of_chain up lo X.galoisCompatibilityAwayFromEll₂
  primeSwitch_of_towerDescent s8 s9 (towerDescent_of_steps X.de up lo X.gt X.attachedProperties_of_chain) K.tyIrr

end DworkFamily
