import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.RootExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.SeparatingFunction

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
variable (p : ℕ) [Fact p.Prime]

theorem quadraticDistinctRoots_holds : edgeQuadraticHasDistinctRoots p := by
  intro F _ _ _ _ _ _ g a b k c H d μ mul ν κ hd _ hs hq
  have key : ∀ i, ∃ y y' : ZMod p, y ≠ y' ∧ y ^ 2 - (1 + ν i) * y - κ i = 0 ∧
      y' ^ 2 - (1 + ν i) * y' - κ i = 0 := by
    intro i
    by_cases hroot : ∃ y : ZMod p, y ^ 2 - (1 + ν i) * y - κ i = 0
    · obtain ⟨y, hy⟩ := hroot
      refine ⟨y, 1 + ν i - y, fun heq => ?_, hy, by linear_combination hy⟩
      exact quadratic_no_double_root p hd hs hq i y hy (by linear_combination heq)
    · push_neg at hroot
      obtain ⟨f, hf, h0, x, hx⟩ := exists_locallyConstant_separating_coset p c H.2.1 i
      exact (false_of_quadratic_no_root p hs hq i hroot f hf h0 x hx).elim
  choose y y' hyy using key
  exact ⟨y, y', hyy⟩

end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
