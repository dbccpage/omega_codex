import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.SpanBasis
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.TangentQuotients
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.EquationCompatibility
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.ColumnCompatibility
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.ChartCompatibility
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.PointValues
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.EtaleSystem
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.SymbolCompatibility
import Gln.AbcConjecture.NumberFields.RelativeDiscriminant.Model.Assembly
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.QuotientOfPolynomials
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.QuotientsInheritIdentities
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.Cramer
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.ChartNaturality
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.ChartSizes
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.ChartCount
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.SizeBounds

namespace AbcNumberFields.Relative
open Model Extra.Towers.Gate

theorem chartModelOf : ChartModelOf := fun bounded =>
  chartModelFromStages combinedEtale
    (pointValuesOf (tangentQuotientsOf bounded cramer) quotientOfPolynomials chartNatural chartSizes legalCharts) spanBasis
    legalCharts (fitOfModelOf bounded inheritQuotients fitEquations fitColumns fitCharts chartNatural) chartModelBounds_holds bounded

end AbcNumberFields.Relative
