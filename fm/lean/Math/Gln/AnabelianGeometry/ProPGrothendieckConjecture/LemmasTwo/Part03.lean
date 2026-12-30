import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.Main

namespace ProPGrothendieck.MotivicMarkedExtensions
def PuncturedLineSectionCriterion : Prop := AbsoluteGenusZero.ForAllSectionsWithMovingCusp fun _ _ _ K Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d N => AbsoluteGenusZero.IsPointSectionOver X K (.id Ω) d ↔ LocalExtensionCondition N
theorem puncturedLineSectionCriterion_of_case_zero (h : N2 0) : PuncturedLineSectionCriterion := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 P' E' P'' E'' _ _ _ _ _ _ _ _ _ _ _ _ d A U α N a b c e f g
  have cg := AbsoluteGenusZero.cg_holds p (n + 1) K Ω P' E' N p2
  have bk : AbsoluteGenusZero.HasLargeCyclotomicCharacter p K K (.id Ω) := ⟨‹_›, fun a => ⟨a, rfl⟩, AbsoluteGenusZero.puncturedLineGenerator_holds p K Ω (.inl ‹_›)⟩
  exact Iff.trans ⟨fun x => cg.1.1 ((cg.2 K Ω _ bk).1 (AbsoluteGenusZero.pointSectionComparison_of_extensionBaseChange AbsoluteGenusZero.curveLessPoint_holds AbsoluteGenusZero.extensionBaseChange_holds p n K Ω P E X p2 P' E' P'' E'' d A U α N a b c e f g K Ω _ bk x)),
    fun x => AbsoluteGenusZero.pointOfFilledCusp_holds p n K Ω P E X p2 P' E' P'' E'' d A U α N a b c e f g K Ω _ bk (cg.1.2 x)⟩ (h p 0 (n + 3) K Ω P' E' N p2 (by omega) rfl)
end ProPGrothendieck.MotivicMarkedExtensions
