import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

section
variable {Y : ClosedProPSurfaceGroupAtEveryPrime p} (S : NodalCurveWithGroup p Y.Q Y.g)

def vertexGroupMapAtEveryPrime (w : Fin (S.r + 1)) : S.X.PointwiseFixingSubgroup (S.M w) →* Y.Q := MonoidHom.mk' (fun s => S.π w s) fun a b => S.mul w _ a.2 _ b.2

theorem exists_pl_not_mk_atEveryPrime (w : Fin (S.r + 1)) : ∃ V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ ¬ S.IsMarkedPlaceAtVertex w V := by
  obtain ⟨z, hz⟩ := S.fin.1.exists_notMem
  obtain ⟨V, a⟩ := PP_singleton_nonempty S.tr z
  refine ⟨V, a.1, ?_⟩
  rintro ⟨b, -, s, m, rfl⟩
  have := smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 m _ (S.curveCondition w).1, fun c => mem_Fx_iff_forall_apply_eq.1 m _ ((S.M w).algebraMap_mem c)⟩) (S.marking₂ b).1
  exact hz ((show _ = z from a.2.2) ▸ this.2.2)

end

end ProPGrothendieck.NodalFibres
