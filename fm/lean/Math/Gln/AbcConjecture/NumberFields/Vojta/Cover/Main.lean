module
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.TrivialCover
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.ClearDenominator
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.TaylorExpansion
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.FormDescent
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.GenericPoint
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.LiftToCover
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.PowerSums
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.RootJets
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.JetSpans
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.TraceForm
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.WeightSum
public import Gln.AbcConjecture.NumberFields.Vojta.Cover.WittRoots

@[expose] public section

namespace AbcNumberFields.V.Cover

theorem coverOf : CoverOf :=
  coverOf_of weightSum baseExists
    (formDescendsOf spanLaws (traceFormOf spanLaws rootJets clearInverse powerSums) expansion wittRoots genericPoint)
    conclusionLifts

end AbcNumberFields.V.Cover
