import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem c0_of : C0 := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 h3 rfl ι
  refine ⟨c0_lp X, fun w => ?_⟩
  obtain ⟨κ, a, b, c⟩ := c0_act X
  obtain ⟨_, k, G, -, -, -, -, -, -, gd, -, -, -, ke, lc⟩ := c1_gr X p2 h3 a b c ι w
  exact c0_gr X G gd ke (lc 0)
end ProPGrothendieck.MotivicMarkedExtensions.G
