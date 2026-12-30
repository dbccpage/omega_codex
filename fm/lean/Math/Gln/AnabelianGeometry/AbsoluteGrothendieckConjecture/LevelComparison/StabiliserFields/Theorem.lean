import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.ProjectiveGroupRankMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fd_in : fd_In p :=
  ⟨CurveSurfaceGroup.curveGroupExists_holds p, CurveSurfaceGroup.curveGroup_freeness_holds p, CurveSurfaceGroup.rankFormula_holds₃ p, ProPCurveIsomorphisms.riemannHurwitzWithPoints_holds, CurveFundamentalGroupGenerators.fundamental_group_generation_holds, CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds⟩
theorem fd_top : OneCaseStatement p → LevelKernelGroupsProperty p → TwistedConjugationAction p → InvertedEdgeVanishes p → Fld_Cut p :=
  fd_main p (fd_in p) (fd_D_main p (PuncturedLineInertia.freeness_holds₅ p) (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.curveGroupMarkedType_holds p)
    fun M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (Qb p) M)

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
