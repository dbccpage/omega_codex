import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.AllOrders
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction

theorem filtrationToAllJets_of_closedFamiliesAreBoundaries_atEveryPrime {p : ℕ} [Fact p.Prime] (hTS : SemisimplePartExists) (hTO : SenOperatorWeightFactsAtEveryPrime p) (hG : GenericOrGeneratorStatementAtEveryPrime p) (hK : KoszulClosedFamiliesAreBoundariesAtEveryPrime p) :
    AuxiliaryFinalStatementAtEveryPrime p := by
  intro B c T hSt l hl V hV hP
  have hT := hTO B c T hSt V hV.1
  obtain ⟨g, α, β, hg, hi⟩ := (hG B c V hV.1).1
  choose y hy using hP
  have h8 := hV.2
  obtain ⟨y0, h1, h2⟩ := exists_uniform_form_weightZero hT (hTS _ _ T) hV.1 (gn α β) (fun r => by unfold gn; split_ifs <;> simp)
    (fun j => (hK B c V hV.1 g α β hg (by omega) j 1).1) y hy
  exact ⟨y0, fun j => ⟨h1, correctedNilpotentPart_eq_rightDefectOperator hT (hTS _ _ T) hV.1 (hl V hV.1) y hy y0 h2 j⟩⟩

end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
