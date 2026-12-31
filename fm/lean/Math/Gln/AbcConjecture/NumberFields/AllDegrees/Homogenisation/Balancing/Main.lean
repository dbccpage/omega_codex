import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedMultiple
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedElement
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.MultipleChoice
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Threshold
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceMap
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexCuts
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexEvaluation
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexBar
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.ReindexUniversalPoint
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.RelationCuts
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.PlaceCofactor
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Annihilation
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Sizes
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.BalancedRelations
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.StageInequalities
import Gln.AbcConjecture.NumberFields.AllDegrees.Lattice

namespace AbcNumberFields.DegreeFree.Homog.Balance

theorem calcOneOf (hE : BalancedElementHyp) (hT : ThresholdLaws) : CalcOneOf :=
  calcOneOf_of (balancedPick (balancedMultiple hE) balancedLaws) (thresholdNumbers hT) balanceSizes balanceSlow
    balanceStages (balanceKills nullMapOfCofactor renameCuts (relationCuts renameCuts mapOEv) placeCofactor mapOEv
      mapOBar relPointRename)

theorem calcOneOf_of_balancedElement (hE : BalancedElement) (hT : ThresholdLaws) : CalcOneOf :=
  calcOneOf hE hT

end AbcNumberFields.DegreeFree.Homog.Balance
