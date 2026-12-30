import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.StabiliserFields.Main

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (fd_D_main faithful_tower_quotient_exists_places fd_d_cyc fd_d_fin fd_d_free map_eq_one_of_fixesMaxProPUnramifiedOutside finite_isPGroup_quotient_of_proP fd_d_triv fd_in)
end AbsoluteGrothendieck.ClosedGroupLevels.Fd

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fd_one : OneCaseStatement p → LevelKernelGroupsStatement p → TwistedConjugationAction p → InvertedEdgeVanishes p → QuotientGenusAndHomologyAction p → Prj_Cut p → LevelNodeIffTree p → TowerQuotientByStabiliser p :=
  fd_main p (fd_in p) (fd_D_main p (PuncturedLineInertia.freeness_holds₅ p) (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.curveGroupMarkedType_holds p)
    fun M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (Qb p) M)

theorem fd_top (h1 : TowerQuotientByStabiliser p) (hA : Alv_Cut p) : Fld_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ _ hN' hle hnz V hV KK _ _ ac' hT F1 _ _ _ _ _ _ q hq
  have ho := (hA hp Γ E π g n α β x H N N' hN' hle hnz).2 V hV
  obtain ⟨h, γ, m, ρ, al, z, X, a, f1, f2, f3, f4, f5, f6, f7, -, f9, f10, f11⟩ :=
    h1 hp Γ E π g n α β x H N N' hN' hle hnz V hV KK ac' hT F1 q hq
  refine ⟨h, γ, m, ρ, al, z, X, a, f1, f2, f3, f4, f5, f6, f7, f10 ho,
    fun hal => ⟨(f9 hal).1, (f9 hal).2, fun he D hD => ?_⟩⟩
  obtain ⟨w, w1, w2, w3⟩ := f11 D hD
  exact ⟨w, w1, (w2 ho hal he).1, (w2 ho hal he).2, w3⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
