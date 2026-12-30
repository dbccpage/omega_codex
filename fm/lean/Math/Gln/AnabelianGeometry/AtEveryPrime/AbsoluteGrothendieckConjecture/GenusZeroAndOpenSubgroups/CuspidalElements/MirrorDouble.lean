import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspidalElements.MirrorDouble
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.BothSides
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mirrorSide_holds_atEveryPrime : MirrorSideAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn
  have hPF : ProP p F := hM.1.2.2.1
  have hD' := double_mirror p hD
  obtain ⟨g1, g2, -⟩ := CuspGroups₂.grp_main p F g n α β x hPF hM.2.1 D G _ _ i' i r _ c0 hD'
  have hO := ORC.cusp_lifts_orthogonal p F g n α β x hPF hM.2.1 D G _ _ i' i r _ c0 hD' hn
  refine ⟨g1, g2, fun b y => ?_, ?_⟩
  · obtain ⟨o1, o2⟩ := hO b y
    have hrel := hD.2.2.2.2.2.2.2.2.1 b
    constructor
    · intro W hWn hWo g' a' b' hS z z' hz hz'
      exact o1 W hWn hWo g' a' b' hS z z' hz (isLift_of_isLift_conj (t b) (by rwa [← hrel]))
    · intro W hWn hWo g' a' b' hS z z' hz hz'
      exact o2 W hWn hWo g' a' b' hS z z' (isLift_of_isLift_conj (t b) (by rwa [← hrel])) hz'
  · intro c c' w w' hw hw' hww
    exact OrthogonalWeightsDouble.weights_orthogonal_in_double_mirror_atEveryPrime p (CuspGroups₂.grp_main p) (mirrorLiftsDescend_holds p)
      (ActionOnDouble.actionExtendsWithConjugator_of_localVanishing_atEveryPrime p (CuspGroups₂.loc_main_of_atEveryPrime p (SurfaceGroupDouble.dbl_main p))) H0 F ρ g n α β x hM D G A B i i' r
      t c0 hD (fun h1 => by omega) c c' w w' hw hw' hww

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspidalElements
