import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.HousesAndNorms
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Weights
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Places
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.NumericalBounds
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.OriginalTowers
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.ExponentTowers
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.RemainderTowers
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.HomogenisedRelationBounds
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.RelationsVanish
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.RingMap
import Gln.AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.RingMapWeight

namespace AbcNumberFields.DegreeFree.Homog

theorem hPre : HomogenisedHypotheses := hPre_of houseLaws weightLaws prePlaces

theorem hVal : HomogenisedPointBounds := hVal_of valNumbers houseLaws valOld quotientTowerValuesSmall_holds remainderTowerValuesSmall_holds

theorem hRel : HomogenisedRelationsVanish₂ := hRel_of relSlow relVanish

theorem mapRel : MapRel := mapRel_of mapHom mapWeight

end AbcNumberFields.DegreeFree.Homog
