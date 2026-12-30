import Gln.Functoriality.SmallRank.Assembly.CMFields.InductionBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GlobalIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SignCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicTensorProduct
structure FunctorialityClauseHypotheses : Prop extends Op1 where
  tt2 : CMBaseChange.ParahoricTensorTransfer
  sch : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  t3 : LocalLanglandsCorrespondence.T3
  exT : LocalLanglandsCorrespondence.ExT
  recS : LocalLanglandsCorrespondence.RecS
namespace FunctorialityClauseHypotheses
variable (O : FunctorialityClauseHypotheses)
include O
theorem smF : SmallExponentRigidity := smf O.core.gl
theorem t3F : T3F := t3f O.core.gl v4 O.toOp1.bcN O.t3 O.exT O.recS O.sch
theorem reX : ReX := auxiliaryDatum O.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms
theorem t4 : TemperedEverywhereOfAlmostEverywhere := t4F O.core.gl O.sch v4 O.toOp1.bcN O.smF (inf4 O.core.gl O.mb) (CMBaseChange.t4F O.core O.tt2) O.t4i RankinSelbergTheory.Main.ms
theorem C3a : TotallyRealAndCMFunctoriality.RamanujanRankLeFive := c3a O.core.gl O.sch v4 O.toOp1.bcN O.smF (inf4 O.core.gl O.mb) (CMBaseChange.t4F O.core O.tt2) O.t4i RankinSelbergTheory.Main.ms
  (CMBaseChange.ramanujan_almost_all_rank_le_five O.core)
theorem tensorSymmetricClause_cmField : C3T := c3t O.core.gl O.sch v4 O.toOp1.bcN O.smF (inf4 O.core.gl O.mb) (CMBaseChange.t4F O.core O.tt2) O.t4i RankinSelbergTheory.Main.ms
  (CMBaseChange.ramanujan_almost_all_rank_le_five O.core)
theorem C3c : TotallyRealAndCMFunctoriality.TemperedOfUnitarySupportAtOnePlace := c3c O.core.gl O.sch v4 O.toOp1.bcN O.smF (inf4 O.core.gl O.mb) (CMBaseChange.t4F O.core O.tt2) O.t4i RankinSelbergTheory.Main.ms
  (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) (CMBaseChange.temperedness_from_infinite_place O.core O.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds)
theorem C2' : TotallyRealAndCMFunctoriality.C2 := c2 O.sch O.toOp1.T2 dict O.smF O.t3F O.t4 O.reX (CMBaseChange.uni O.core.gl)
theorem C4 : TotallyRealAndCMFunctoriality.SymmetricPowerFunctorialityGL2 := c4 O.sch O.core.gl O.toOp1.T2 dict O.smF O.t3F O.reX (CMBaseChange.uni O.core.gl) O.C3a
  (c4s O.core.gl O.toOp1.dn O.toOp1.bcN (CMBaseChange.e1' O.core).2.2)
end FunctorialityClauseHypotheses
end TotallyRealFunctoriality
