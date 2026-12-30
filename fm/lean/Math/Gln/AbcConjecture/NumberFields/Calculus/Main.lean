import Gln.AbcConjecture.NumberFields.Calculus.Assembly
import Gln.AbcConjecture.NumberFields.Calculus.MirrorAnnihilator
import Gln.AbcConjecture.NumberFields.Calculus.RelativeDimensionLowerBound
import Gln.AbcConjecture.NumberFields.Calculus.IndexLocality
import Gln.AbcConjecture.NumberFields.Calculus.GridVanishing
import Gln.AbcConjecture.NumberFields.Calculus.TemplateInequalities
import Gln.AbcConjecture.NumberFields.Calculus.TemplateWellFormed
import Gln.AbcConjecture.NumberFields.Calculus.TemplateFit
import Gln.AbcConjecture.NumberFields.Calculus.TemplateAdmissibleValues
import Gln.AbcConjecture.NumberFields.Calculus.ValueAtGridPoint
import Gln.AbcConjecture.NumberFields.Calculus.StageInduction
import Gln.AbcConjecture.NumberFields.Calculus.ProductWeightedDegree
import Gln.AbcConjecture.NumberFields.Calculus.PlaceFormDegrees
import Gln.AbcConjecture.NumberFields.Calculus.PlaceFormPowers
import Gln.AbcConjecture.NumberFields.Calculus.TaylorExpansionModuloGrid
import Gln.AbcConjecture.NumberFields.Calculus.DimensionRecursion
import Gln.AbcConjecture.NumberFields.Calculus.LastStageVanishing
import Gln.AbcConjecture.NumberFields.Calculus.RelationProducts

namespace AbcNumberFields.BlockC

theorem calcOf_sizeBound_of_relationProducts (h : C9Y) : CalcOf szC :=
  calcOf_sizeBound_of_local_lemmas c1 c1e c1f c2 (templatesWellFormed_of_countExceedsError c11) c8f c8v c8s stageProductMemOfParts_holds c9c c9d h uniformizerPowMem_holds taylorExpansionAtCopy_holds c10 lastStageVanishes_holds c11

theorem calcOf : CalcOf szC := calcOf_sizeBound_of_relationProducts c9y

end AbcNumberFields.BlockC
