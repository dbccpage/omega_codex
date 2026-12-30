import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.LocalStructure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Statement

noncomputable section

namespace PadicSections
namespace G

theorem exists_frobenius_at_place_of (h : FrobeniusExistsAtValuationRing) : ExistsFrobeniusAtPlace := by
  intro p _ F K' _ _ _ _ _ hK s hs
  exact h p F K' hK Fact.out s hs

theorem inertialPair_of_frobeniusExistsAtValuationRing (hN : FunctionFieldGaloisInertia) (hR : RatFuncZModIsFunctionField) (hF : FrobeniusExistsAtValuationRing) :
    InertialPairOfNontrivialImage :=
  inertialPair_of_existsFrobeniusAtPlace hN hR (exists_frobenius_at_place_of hF)

end G
end PadicSections
