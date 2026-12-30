import Gln.AbcConjecture.NumberFields.Vojta.TripleExponential.Main
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.QuotientHeight
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.RootHeight
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.KernelMinor
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.InverseInRoot
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.FactorHeight
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.EtaleParameters
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericRelation
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericDerivative
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.MinimalFactor
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.Generator
import Gln.AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelAtPoint

namespace AbcNumberFields.Extra.Towers.Fibre
open AbcNumberFields.V.Four

theorem fibreStages (laws : PolyDominatingIterateLaws) : FibreStages where
  laws := laws
  height := quotientHeights
  root := rootHeights
  kernel := kernelMinors
  inverse := inversesInRoot
  parameters := etaleParametersOf
  factor := factorHeightOf
  generator := generatorOf genericRelationOf genericDerivative minimalFactor
  model := AbcNumberFields.Extra.Towers.Fibre.modelAtPoint_of

end AbcNumberFields.Extra.Towers.Fibre
