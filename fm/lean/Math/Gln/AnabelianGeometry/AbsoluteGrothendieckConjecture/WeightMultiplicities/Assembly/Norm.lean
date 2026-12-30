import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.NormalisersIntersections
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.SenWeightsSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem normSurjectiveIndexP_holds₂ : NormOrNormalizerProperty p := by
  intro F _ _ _ _ _ _ g n α β x hP hM c t hc ht
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, u, c0, hD, -⟩ :=
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  have hPD : ProP p D := hD.1
  have hSD := hD.2.1
  have hi : Continuous i := hD.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hmax : MaxCyc (i c) := grp_max p hPD ⟨_, A, B, hSD⟩ i r hi hr hri hc
  have h1 : i t * i c * (i t)⁻¹ ∈ Cyc (i c) := by
    have := grp_map_mem i hi (ht (grp_self _))
    rwa [map_mul, map_mul, map_inv] at this
  have h2 := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.maximalProcyclicSelfNormalizing_holds p D _ A B hPD hSD (i c) (i t) hmax (grp_le_of_mem h1)
  have h3 := grp_map_mem r hr h2
  rwa [hri, hri] at h3

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
