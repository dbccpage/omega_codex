import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.LFunctions.StrongMultiplicityOne.EulerProductPoles
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open NumberField Filter
open UnitaryLift (cP)
namespace UnitaryTraceFormula
theorem strongMultiplicityOneSplit_holds₄ : StrongMultiplicityOneSplit := by
  intro E _ _ A B h1 h2
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  obtain ⟨c, tg⟩ := CyclicBaseChange.Top.tGx E (Or.inr inferInstance)
  refine EulerProductPoleOrder.core I (fun π hπ => (h1 π hπ).1) (fun π hπ => ?_) ?_
  · obtain ⟨u, φ, hφ⟩ := h1 π hπ
    exact (CyclicBaseChange.Top.cls E c tg.1 (CyclicBaseChange.exI φ) (CyclicBaseChange.Top.invI E φ) π u).1 hφ
  · filter_upwards [h2] with w hw hs
    refine hw ?_
    have e : AutomorphicTensorProduct.cv w = AutomorphyLiftingStatement.conjPlace E w := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w
    intro h
    exact hs (e.trans h)
end UnitaryTraceFormula
