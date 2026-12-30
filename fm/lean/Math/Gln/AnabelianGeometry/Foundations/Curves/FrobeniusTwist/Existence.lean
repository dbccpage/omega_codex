import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceFromParts
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceForModels
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedModel02

noncomputable section

namespace PadicSections.G.Existence₃

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobenius_twist_existence (hKp : PlaceDivisorFunctionFieldClause) (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) : FrobeniusTwistExistence :=
  PadicSections.G.ExistenceFromParts.frobenius_twist_existence_of_parts (PadicSections.G.ModelCopyExistence.modelOfIrreducibleSub_of hKp hSp0 hJR hJ8 hJ8L) PadicSections.G.TwistModelExistence.frobeniusTwistModel_holds

end PadicSections.G.Existence₃
