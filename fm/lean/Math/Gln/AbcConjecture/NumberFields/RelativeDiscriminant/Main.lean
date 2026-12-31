import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Assembly
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.CalculusAtEmbedding
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.PolynomialConstants
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.RescaledProductFormula
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.StagesPowerRatio
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.OnePlaceProductFormula
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.StageDeductions
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.CoverProductFormula
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.MonomialProductFormula
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ChartChoice
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ChartModel
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.TorusChartEstimate
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality02
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.RootCongruence
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.ArcRoots
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeBounds
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeMinor
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.PlacesOver
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.RamificationSum
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.CuspSum
import Gln.AbcConjecture.NumberFields.HeightInequalities.Relative.Symbols
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.TangentBasis
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.EtaleFormalArc
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.CoordinateElimination
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ZeroDimensionalHeight
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ArcsOrRelation
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.LatticeBoundMonotone
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.DescentStep
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.EtaleDescent
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.ExponentialTowerBounds

namespace AbcNumberFields.Relative

theorem relative : (∀ r n, RelativeAt r n (relativeFactor r n) (relativeExp r n)) ∧ AbcRelative :=
  relative_of
    ⟨calcPowerOf, fieldLeaves, widePowerOf, stagesPowerOf, masterPowerOf, Parts.rationalPowerOf, coverPowerOf,
      monomialFormulaOf⟩
    ⟨chartChoiceOf, chartModelOf, torusInequalityOf_of_charts, torusOf⟩
    ⟨rootCongruenceOf, arcRootsOf, slopeBoundsOf, slopeMinorOf, placesOver, ramificationSum, cuspSum,
      Parts.rowBoundOf, Parts.slopeGainOf, symbolsOf⟩
    ⟨tangentBasis, etaleArc, nextStateOf, zeroStateOf, arcsOrRelationOf, stateSystem, coefficientHeight, gainMono,
      stepDownOf, descentOf, towerBounds⟩

theorem abcRelative : AbcRelative := relative.2

end AbcNumberFields.Relative
