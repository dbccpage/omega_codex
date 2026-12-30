import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.Induction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem alpha_of (hDBL : ExistsSurfaceDouble p) (hUPW : WreathExtensionOfMaps p) : SingleRelationModP p := by
  intro F _ _ _ _ _ _ g n α β x hP hM V hV m cu τ μ y hC
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := hDBL F g n α β x hP hM
  obtain ⟨r', hD', hr'⟩ := alpha_retr p hP hD
  have hG : 2 * g + n - 1 + 1 = 2 * g + n := by have := hM.1; omega
  exact (alpha_count p hUPW hP hM hD' hG hr' V hV hC).1

theorem alpha_main : SingleRelationModP p := alpha_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct.wreathExtensionOfMaps_holds p)

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
