import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.Action
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.PairToriOfLevels
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.PairUnipotentOfTori
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.PairProductOfUnipotent
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.PlaneLevelsOfRule
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.PlaneBasePoint
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionOfPlanes

namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree

theorem wittActionOf : WittActionOf :=
  wittActionOf_of pairToriOfLevels pairUnipotentOfTori pairProductOfUnipotent planeLevelsOfRule planeBase
    actionOfPlanes

end AbcNumberFields.DegreeFree.Continued
