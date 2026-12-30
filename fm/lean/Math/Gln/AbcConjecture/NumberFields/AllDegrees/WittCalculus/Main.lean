import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.GridLemma
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.MirrorAnnihilator
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelativeDimensionLowerBound
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.IndexLocality
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.PlaceReadingDegrees
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.PlaceFormPowers
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelationProducts
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.TaylorExpansionModuloGrid
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.StageInduction
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.DimensionRecursion
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.LastStageVanishing
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.TemplateOnePlace
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.ValueAtGridPoint
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.AdmissibleValues
import Gln.AbcConjecture.NumberFields.AllDegrees.WittCalculus.PointRepresentatives
import Gln.AbcConjecture.NumberFields.Calculus.TemplateInequalities
import Gln.AbcConjecture.NumberFields.Calculus.ProductWeightedDegree
import Gln.AbcConjecture.NumberFields.Calculus.TemplateFit
import Gln.AbcConjecture.NumberFields.Calculus.TemplateWellFormed
import Gln.AbcConjecture.NumberFields.Effective.Homogenization.TemplateWeights

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC

theorem calcAdicOf (hT : ThresholdLaws) : CalcAdicOf :=
  calcAdicOf_of hT mirrorRules mirrorEnd indexLocal gridSpan (templatesWellFormed_of_countExceedsError c11) c8f
    (algOfLeaves indexLocal c11 c9c degStage relStage placeStage copyStage) recStage endStage c11
    E.Homog.templateWeightLeOne_holds tplOnePlace slowAtGrid valuesOfFit repsOfPoint

end AbcNumberFields.DegreeFree.Calc
